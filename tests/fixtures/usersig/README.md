# Authenticator state for the user-signature test

`authstate-342086723.obj` is one `Object` (BCS, 28,235 bytes): the authenticator state's inner
field object, `0x2::dynamic_field::Field<u64, 0x2::authenticator_state::AuthenticatorStateInner>`
owned by 0x7, as transaction 1 (an `AuthenticatorStateUpdate`) of mainnet checkpoint 342086723
wrote it: bytes [37396, 37396 + 28235) of that checkpoint's blob, cut out with
`Sui.UserSigJwk.ofObject` over `Sui.index`. It holds 63 active JWKs.

That blob is `vectors/sig-corpus/aux-src/342086723.chk` of zui's corpus (sha256
`240e66165a6770ec24ce0b8b70e8f9d2500a4aca9d1720a78ddd392cb59f6674`, as listed in
`aux-src/SOURCE`), the checkpoint that wrote the 0x7 version current at checkpoints 342451157 to
342451161 (epoch 1303 to 1304). `tests/sui_usersig.lean` starts the JWK set from it, the way a
follower starts from the field object the epoch bundle carries, and checks the zkLogin signature
in 342451159 against it.

# A transaction signed through an address alias

`alias-349802530.binpb.zst` is mainnet checkpoint 349,802,530 as the public bucket served it
(373,541 bytes, sha256 `f03edf38371d416e05f974511a0b2fd56007d33e069c8e9f47933145c65a8699`).
Its transaction 100 is sent by `0x3047b525…0de5` and signed (Ed25519) by `0x3fab198a…9872`; the
contents (V2) pin version 1,098,242,380 of the sender's AddressAliases object. `tests/sui_follow.lean`
checks it with that version held (listing the signing address, or only the sender), not held, and
with another version held. See docs/LIVE.md.

# The start of an epoch with no JWK set

`jwkupdate-349229179.binpb.zst` and `zklogin-349229212.binpb.zst` are mainnet checkpoints
349,229,179 and 349,229,212 of epoch 1323, as the public bucket served them (54,742 bytes, sha256
`6e63e6846e29d10c6129f935f41d002ae38c5077692181d2cf980d3b019588e2`; 73,841 bytes, sha256
`dbc602c1c424fbf231994c3399615f527faeb1f2d38259620a838ed3e0da365c`). The end of epoch 1322
(349,229,177) does not write the authenticator state, so a follower starting at 349,229,178 holds
no JWK set; 349,229,179 is the epoch's first `AuthenticatorStateUpdate`, and transaction 24 of
349,229,212 is signed with zkLogin. `tests/sui_follow.lean` checks that the state 349,229,179
writes is adopted, and that the zkLogin signature then verifies.
