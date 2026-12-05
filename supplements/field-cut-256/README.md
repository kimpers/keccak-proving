# Replay: 256 binary products require at least 449 input coefficients

Supplement to the [written argument on Keccak #102](https://github.com/MuncleUscles/keccak-proving/pull/102#issuecomment-7447728220). This directory is not a protocol submission and does not change the merged note, its award, or its signed files.

`FieldCutReplay.lean` starts from the ordinary binary linear packing model and proves `RankSevenConcrete.width256_of_wordCover`. Its explicit premise `WordCover` asks one divisibility question for each nonzero eight-bit polynomial. The proof includes #102’s earlier width inequality; that inequality is not an additional premise of the final theorem.

From this directory, in a configured Lean project with **Lean 4.36.0** and **Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`**:

```sh
lake env lean --trust=0 -DmaxHeartbeats=4000000 FieldCutReplay.lean
python3 -I field-cut-quotients.py
```

The expected final Lean line names `RankSevenConcrete.width256_of_wordCover` and lists only `propext`, `Classical.choice`, and `Quot.sound`. The Python command writes `field-cut-quotients.bin` beside the script. Its 255 six-byte records give a place label and little-endian quotient; a separate multiplication check tests the identity for each record and rejects a one-bit mutation of every quotient. Expected SHA-256: `bc86fdbcb256dd9c163010ee0a38b0f505e0134bfc54ddf6457feb8b64c10536`. The Python check is **not imported as a Lean proof of `WordCover`**. Gas, packing constructions, and optimality at 256 channels are not asserted.

## Attribution and exact sources

The replay includes work from Keccak [#23](https://github.com/MuncleUscles/keccak-proving/pull/23), [#24](https://github.com/MuncleUscles/keccak-proving/pull/24), [#34](https://github.com/MuncleUscles/keccak-proving/pull/34), [#49](https://github.com/MuncleUscles/keccak-proving/pull/49), [#93](https://github.com/MuncleUscles/keccak-proving/pull/93), and the [archived #102 formal draft](https://github.com/kimpers/keccak-proving/tree/b0b8ab5f0a4dcd381e2453a77ee8b115afef8ce1). These sources are distributed under the repository’s Apache-2.0 license. Existing results remain attributable to their original authors. The supplement selects independent coordinates from each residue group, combines their field capacities after trimming, and applies shortening to the resulting cutoff of 127. The sharper general additive constant in the written argument uses [#122](https://github.com/MuncleUscles/keccak-proving/pull/122); the 449 endpoint in the replay does not need that improvement.

`field-cut-provenance.json` pins the six input artifacts, their selected theorems, and the replay digest. To verify it, provide a local Git repository containing the listed canonical commit and the archived #102 commit:

```sh
python3 -I check-replay-provenance.py /path/to/keccak-proving > /tmp/field-cut-provenance.json
cmp field-cut-provenance.json /tmp/field-cut-provenance.json
```
