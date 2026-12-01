# Captured Mainnet Proofs for Mid-Epoch Bootstrap Tests

All files in this directory are genuine Sui Mainnet proofs captured via `leansui verify-object`
from `https://fullnode.mainnet.sui.io`, anchored back to `mainnetGenesisDigest` through
`data/epochs/mainnet.epochs` and BLS12-381 end-of-epoch handoffs (`tests/fixtures/objverify/eoe_1324.pb`,
`tests/fixtures/objverify/eoe_1325.pb`, and `eoe_1326.pb`):

- `eoe_1326.pb`: Mainnet end-of-epoch checkpoint `350653664` (epoch 1326 -> 1327 BLS handoff).
- `auth0x7/`: Mainnet `0x7` (`0x2::authenticator_state::AuthenticatorState`, version `1117180014`,
  state version `1`) and its derived inner dynamic field `0xcfecb053…7ae7`
  (`Field<u64, AuthenticatorStateInner>`, 61 active JWKs), both certified at checkpoint `350653666`
  (epoch `1327`).
- `alias0xa/`: Mainnet `0xa` (`0x2::address_alias::AddressAliasState`, version `1098242378`,
  state version `0`), certified at checkpoint `349112957` (epoch `1322`).
- `alias_3047b525/`: Mainnet derived `0x2::address_alias::AddressAliases` object
  `0xd27d180c…b44` (version `1098242380`) for signer `0x3047b525…0de5` (authorizing
  `0x3fab198a…9872` as used in mainnet checkpoint `349802530` tx 100), certified at checkpoint
  `349765570` (epoch `1324`).
