// A TLS 1.3 server on 127.0.0.1 that answers every request with one hostile or merely odd response,
// for tests/hostile/run.sh. The client does not check certificates, so any key will do.
//
//   node server.js CERT KEY PORT MODE
//
// MODE:
//   huge-length   Content-Length: 999999999999999, then zeros as fast as the client reads them
//   huge-chunk    a chunked body whose first chunk claims 0x7fffffffffff bytes, then zeros
//   trickle       Content-Length: 1000, then one byte every 2 s
//   tiny-chunks   about 7 MB of data in one-byte chunks (42 MB on the wire), then the last chunk
//   endless       a close-delimited body of zeros that never ends
const tls = require('tls');
const fs = require('fs');
const [cert, key, port, mode] = process.argv.slice(2);

const zeros = Buffer.alloc(65536);
const stream = (s, head, block, limit, tail) => {
  s.write(head);
  let sent = 0;
  const pump = () => {
    while (sent < limit) {
      sent += block.length;
      if (!s.write(block)) { s.once('drain', pump); return; }
    }
    if (tail) s.write(tail);
  };
  pump();
};

const server = tls.createServer({ key: fs.readFileSync(key), cert: fs.readFileSync(cert), minVersion: 'TLSv1.3' }, (s) => {
  s.on('error', () => {});
  let req = Buffer.alloc(0);
  let answered = false;
  s.on('data', (d) => {
    req = Buffer.concat([req, d]);
    if (answered || req.indexOf('\r\n\r\n') < 0) return;
    answered = true;
    if (mode === 'huge-length') {
      stream(s, 'HTTP/1.1 200 OK\r\nContent-Length: 999999999999999\r\n\r\n', zeros, 4e9, null);
    } else if (mode === 'huge-chunk') {
      stream(s, 'HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n7fffffffffff\r\n', zeros, 4e9, null);
    } else if (mode === 'trickle') {
      s.write('HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\n');
      const t = setInterval(() => s.write('x'), 2000);
      s.on('close', () => clearInterval(t));
    } else if (mode === 'tiny-chunks') {
      stream(s, 'HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n', Buffer.from('1\r\nA\r\n'.repeat(10000)), 42e6,
        '0\r\n\r\n');
    } else if (mode === 'endless') {
      stream(s, 'HTTP/1.1 200 OK\r\nConnection: close\r\n\r\n', zeros, 1e12, null);
    }
  });
});
server.on('error', (e) => { console.error('listen error', e.message); process.exit(1); });
server.listen(Number(port), '127.0.0.1', () => console.error('listening', port));
