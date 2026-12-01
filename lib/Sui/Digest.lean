import Crypto.Blake2b
import Sui.Checkpoint

/-!
# Sui digests and signed messages

A Sui digest is BLAKE2b-256 of the Rust type's serde name, `"::"`, and the value's BCS bytes
(sui-types `crypto.rs`, the `BcsSignable` blanket impl): `TransactionData::`,
`TransactionEffects::`, `TransactionEvents::`, `CheckpointSummary::`, `CheckpointContents::`,
`Object::`, `SenderSignedData::`. BCS being canonical, the bytes are taken straight from the blob
(`Sui.Checkpoint.index` ranges), never re-encoded.

Signed messages are `BCS(IntentMessage { intent, value })`: the three intent bytes (scope,
version 0, app id 0 for Sui) then the value. A user signs `00 00 00 ++ TransactionData` (and
those bytes sit in the blob right before the data); the validators BLS-sign a checkpoint as
`02 00 00 ++ CheckpointSummary ++ epoch (u64 LE)`, the summary wrapped in an intent message and
followed by the epoch (sui-types `AuthoritySignInfo::add_to_verification_obligation`).
-/

namespace Sui

/-- The bytes a digest covers: the type name, `"::"`, and the value's BCS bytes. -/
def digestInput (name : String) (b : ByteArray) (s : Bcs.Span) : ByteArray :=
  (name ++ "::").toUTF8 ++ s.bytes b

def digestOf (name : String) (b : ByteArray) (s : Bcs.Span) : ByteArray :=
  Blake2b.hash256 (digestInput name b s)

def summaryDigest (b : ByteArray) (s : Bcs.Span) : ByteArray := digestOf "CheckpointSummary" b s
def contentsDigest (b : ByteArray) (s : Bcs.Span) : ByteArray := digestOf "CheckpointContents" b s
/-- The transaction digest: over `TransactionData` (not the signed envelope). -/
def transactionDigest (b : ByteArray) (s : Bcs.Span) : ByteArray := digestOf "TransactionData" b s
def effectsDigest (b : ByteArray) (s : Bcs.Span) : ByteArray := digestOf "TransactionEffects" b s
def eventsDigest (b : ByteArray) (s : Bcs.Span) : ByteArray := digestOf "TransactionEvents" b s
def objectDigest (b : ByteArray) (s : Bcs.Span) : ByteArray := digestOf "Object" b s

/-- The digest of a whole signed transaction (`SenderSignedData::` over the envelope's data:
the `transaction` range of the index without the empty signature info, which has no bytes). -/
def senderSignedDataDigest (b : ByteArray) (s : Bcs.Span) : ByteArray := digestOf "SenderSignedData" b s

/-- What a user signs for a transaction: `IntentMessage(TransactionData scope, data)`, which is
the three bytes before the data in the blob and the data. -/
def transactionSigningBytes (b : ByteArray) (data : Bcs.Span) : ByteArray :=
  b.extract (data.off - 3) data.stop

def transactionSigningDigest (b : ByteArray) (data : Bcs.Span) : ByteArray :=
  Blake2b.hash256 (transactionSigningBytes b data)

/-- The exact bytes the committee BLS-signs for a checkpoint:
`02 00 00 ++ CheckpointSummary ++ epoch (u64 LE)`. -/
def checkpointSignedMessage (b : ByteArray) (summary : Bcs.Span) (epoch : UInt64) : ByteArray :=
  let m := ByteArray.empty.push 2 |>.push 0 |>.push 0
  Fast.push64 (m ++ summary.bytes b) epoch

/-- BLAKE2b-256 of the signed message (the truth files' `sd` of a summary). -/
def checkpointSigningDigest (b : ByteArray) (summary : Bcs.Span) (epoch : UInt64) : ByteArray :=
  Blake2b.hash256 (checkpointSignedMessage b summary epoch)

end Sui
