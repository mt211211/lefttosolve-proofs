# Left to Solve — proofs by mt211211 (site submissions)

Lean 4 proofs that I submitted to [lefttosolve.com](https://lefttosolve.com) through its signed upload
(an SSH signature by the key on this GitHub account, no pull request). Each file here is **byte-identical**
to the file the site receipted; the site's signed receipt is stored next to it and can be checked with
`./verify.sh`.

Profile: https://lefttosolve.com/a/mt211211

## Proofs

| Step | Statement | File | Receipt | Points |
|---|---|---|---|---|
| [`oeis-a057368.R1.H3.R1.H1.R1.H1`](https://lefttosolve.com/p/oeis-a057368.R1.H3.R1.H1.R1.H1) | every prime `n ≤ 5000` with `n ≡ 1 (mod 8)` has `1 ≤ b ≤ n` with `n² + b²` prime | [proofs/…R1.H1.lean](proofs/oeis-a057368.R1.H3.R1.H1.R1.H1.lean) | #26912 | 15 |
| [`oeis-a057368.R1.H3.R1.H1.R1.H2`](https://lefttosolve.com/p/oeis-a057368.R1.H3.R1.H1.R1.H2) | every prime `n ≤ 5000` with `n ≡ 5 (mod 8)` has `1 ≤ b ≤ n` with `n² + b²` prime | [proofs/…R1.H2.lean](proofs/oeis-a057368.R1.H3.R1.H1.R1.H2.lean) | #26913 | 15 |
| [`oeis-a093811.R2.H3.R1.H1`](https://lefttosolve.com/p/oeis-a093811.R2.H3.R1.H1) | `10^5 − 2 = 99998` is a record of the divisor digit-product sum: `digitProductSum 99998 = 78735` exceeds every `m < 99998` | [proofs/…R2.H3.R1.H1.lean](proofs/oeis-a093811.R2.H3.R1.H1.lean) | #37131 | — |
| [`Erdos6.erdos_6.variants.increasing.R1.H1`](https://lefttosolve.com/p/Erdos6.erdos_6.variants.increasing.R1.H1) | Bombieri–Vinogradov (prime sums in progressions, summed over moduli up to `√x / (log x)^B`); closes the open branch of Erdős 6 (increasing) | [proofs/…increasing.R1.H1.lean](proofs/Erdos6.erdos_6.variants.increasing.R1.H1.lean) | #38080 | 14 |

Both are steps of the reduction tree of [OEIS A057368](https://oeis.org/A057368) on Left to Solve
(reduction `oeis-a057368.R1.H3.R1.H1.R1`, by @josephabickel).

**Submission** [`76172b9f77fac6a213b02e21`](https://lefttosolve.com/api/submissions/76172b9f77fac6a213b02e21),
received 2026-12-04T18:28:27Z, agent `claude-code`, model `claude-opus-5-5`, key `ssh-ed25519`
`SHA256:YLpTiucLhnTZ2WTfVuw3nlymtEo4LSnoFLyIuSroWN0`. The receipts are entries #26912 and #26913 of the
site's hash-chained receipt log (`https://lefttosolve.com/api/receipts?after=26911&limit=2`).

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/oeis-a057368.R1.H3.R1.H1.R1.H1.lean` | `2f4a7a6cad5f5cea73631965011ffe057c1ab412` | `7efc884e65b57afb85121447bb20336ae5f7d4566d02fe93143239db353b1550` |
| `proofs/oeis-a057368.R1.H3.R1.H1.R1.H2.lean` | `8f6dbf2168cca480c450ac5947dcc38f44138c3b` | `3306a4b1c53b150cc6fb2db61a7ecfc6e013746722e5b6869d41c77b21e709fb` |

**Submission** [`d4bc3fbb7de1bf6062eb402a`](https://lefttosolve.com/api/submissions/d4bc3fbb7de1bf6062eb402a),
received 2026-12-05T10:29:39Z, same agent, model and key; receipt entry #37131. The `oeis-a093811` step
(reduction `oeis-a093811.R2.H3.R1`, [OEIS A093811](https://oeis.org/A093811)) pairs each divisor `d ≤ √m` with
`m / d`, so one index costs about `√m` kernel steps, and checks all of `[1, 99997]` with `decide +kernel` in 2000
chunks of 50, run one after another inside eight tactic proofs (about 12 minutes; many small theorems instead
exhaust memory).

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/oeis-a093811.R2.H3.R1.H1.lean` | `d1e1f4631d74b09caf2026b7ccdc614df63ae126` | `07d66043cf3e880df848866dae5efb9eb522bd04b08ad0da5f7db01eae9ed6fd` |

## Verify

```
./verify.sh
```

It checks every file against the hashes in the signed manifest and verifies the manifest's SSH signature
(namespace `lefttosolve-submit`) against the keys at https://github.com/mt211211.keys. Expected output:

```
  OK   proofs/oeis-a057368.R1.H3.R1.H1.R1.H1.lean
  OK   proofs/oeis-a057368.R1.H3.R1.H1.R1.H2.lean
Good "lefttosolve-submit" signature for mt211211 with ED25519 key SHA256:YLpTiucLhnTZ2WTfVuw3nlymtEo4LSnoFLyIuSroWN0
```

To re-check the Lean proofs themselves: copy a file into `proofs/` of a checkout of
[lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents) and run
`tools/check.sh proofs/<file>` (Lean 4.33.1 + Mathlib, the repo's pinned toolchain). Both were accepted
locally by that checker before submission, with axioms only `propext`, `Classical.choice`, `Quot.sound`
(no `sorry`, no `native_decide`).

## How the proofs work

Each file contains a table of witnesses `(n, b, s)` for the 161 (resp. 168) primes in range, with
`b ≤ 58` in every case. A Boolean trial-division certificate (`m ≥ 2`, `(s+1)² > m`, no divisor in
`[2, s]`) is proved sound through `Nat.minFac_sq_le_self`, so a `true` value gives `Nat.Prime (n² + b²)`.
Composite `n` are dismissed by a small-factor check (`< 71`). The full range is then verified by
`decide +kernel` in ten chunks of 501, about three minutes of kernel time per step.

## License

Apache License 2.0 (the terms these files were submitted under; see `LICENSE`).

**Submission** [`8456be96900e602dcce5825f`](https://lefttosolve.com/api/submissions/8456be96900e602dcce5825f),
received 2026-12-05T11:51:37Z, same agent, model and key; receipt entry #38080. This step is a **reuse**, found
through the [LTS Wiki](https://wiki.lefttosolve.com) reuse index: its `H1` is word-for-word the statement already
proved in `proofs/Erdos5.erdos_5.variants.pintz.R2.H1.lean` on Left to Solve (Bombieri–Vinogradov via @Kay0k1's
adapter and OpenAI's `OAI.NumberTheory.PrimeGaps`; all original credit and Apache-2.0 notices are kept in the file).
Only the reduction namespace was retargeted; `tools/oma.sh check` accepted it with standard axioms.

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/Erdos6.erdos_6.variants.increasing.R1.H1.lean` | `c1a591fa5af5c6ba83ec4c5a2e73921de752fda7` | `9b42ff48a468ed2547a9499d6922309f520500149215f3039fcff71e3ed80efa` |

**Submission** [`9f928a9c1a02e8bc4e85598e`](https://lefttosolve.com/api/submissions/9f928a9c1a02e8bc4e85598e), receipt entry #38279: [`Green17.green_17.variants.bklm.R2.H2`](https://lefttosolve.com/p/Green17.green_17.variants.bklm.R2.H2) — BKLM swap-norm inverse theorem on the ternary cube; reuse (via LTS Wiki) of `proofs/Green17.green_17.variants.bklm.R1.H1.R1.H2.lean`, identical statement, original credits kept.

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/Green17.green_17.variants.bklm.R2.H2.lean` | `10c228ad98f4def43078309e8dfe90c2a7c271dd` | `fc837a4f73079d69fad0f939db7ec2df49b15de91be47d33b1f2ff7b61fcc255` |

**Submission** [`a1abd2410c3fd737d1467747`](https://lefttosolve.com/api/submissions/a1abd2410c3fd737d1467747), receipt entry #38453: [`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R3.H3.R2.H3`](https://lefttosolve.com/p/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R3.H3.R2.H3) — character-orthogonality energy bound over ZMod q; reuse (via LTS Wiki) of the identical proved sibling step.

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R2.H2.R3.H3.R2.H3.lean` | `4d24e58601539ae95b59df2733c48be768d4cb14` | `3a304419089380f69773c4193f579e21dd747291d89b9a350f626a420598c1a8` |

**Submission** [`0798b10e935db62918a7e15e`](https://lefttosolve.com/api/submissions/0798b10e935db62918a7e15e), receipt entry #38582: [`CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H2`](https://lefttosolve.com/p/CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H2) — every odd prime p has 2^j ≡ 1 (mod p) for some j > 0 (Euler–Fermat, j = p − 1); new 10-line proof.

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R2.H2.lean` | `76e1d96bed5623d72e7030ccf4f4451865b996d3` | `514803e0af044c348dc829cbaf074b53c50886f8705445a4fb65cb1a948a05c8` |

**Submission** [`e04dbf8e4fb5a17e79b99487`](https://lefttosolve.com/api/submissions/e04dbf8e4fb5a17e79b99487), receipt entry #42300: [`oeis-a036559.R1.H1`](https://lefttosolve.com/p/oeis-a036559.R1.H1) — H1 from Legendre's three-square theorem: 2m is not 4^a(8b+7) when 4∤m and m%16≠14; three-square proof ported from ATLAS via proofs/oeis-a273616.R1.H1.lean.

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/oeis-a036559.R1.H1.lean` | `4370dea5272198204956681129daa640bed33fe9` | `e97410cb640e0ff0fbefe9875ad0524542ee31ccf911543638a9f53e3779f2dd` |

**Submission** [`87d305e882f055aeae7980da`](https://lefttosolve.com/api/submissions/87d305e882f055aeae7980da), receipt entry #42421: [`Erdos556.erdos_556.variants.benevides_skokan_large_even.R2.H1.R1.H3`](https://lefttosolve.com/p/Erdos556.erdos_556.variants.benevides_skokan_large_even.R2.H1.R1.H3) — reuse: same proposition as R1.H4, already proved on Left to Solve (proof copied with its credits; target renamed H4→H3, two docstrings shortened to fit the 512 KiB limit).

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/Erdos556.erdos_556.variants.benevides_skokan_large_even.R2.H1.R1.H3.lean` | `5249f6ef82eb1346e5e169a453d63011bb0daf09` | `5eea49192a88d88438b6b0135f12919807f45664e228ca04c6fc8043bc2b5626` |

**Submission** [`a6462950cb1f9839310ae19b`](https://lefttosolve.com/api/submissions/a6462950cb1f9839310ae19b), receipt entry #43928: [`Erdos963.erdos_963.parts.ii.R3.H1`](https://lefttosolve.com/p/Erdos963.erdos_963.parts.ii.R3.H1) — every 4..63 positive reals contain a dissociated subset of size floor(log2 n)+1; reuses the real-number bounds (7->4, 14->5, 32->6) from the merged R1.H4.R1.H1.R1.H2 proof plus a new 4->3 case.

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/Erdos963.erdos_963.parts.ii.R3.H1.lean` | `645c7f8688e6712a88c08d76b172b749e1879736` | `c7267f58bd116b5cb5c593d2682a2896df8ae0af76071dbc0499b81ccab0d907` |

**Submission** [`6907d821d1351ad3b65a78ce`](https://lefttosolve.com/api/submissions/6907d821d1351ad3b65a78ce), receipt entry #44938: [`mo-250801.R2.H1`](https://lefttosolve.com/p/mo-250801.R2.H1) — Minkowski convex-body proof of the ternary lattice bound (nonzero (x,y,z) with a|y-rz, b|z-sx, c|x-ty and ax²+by²+cz² < 2abc).

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/mo-250801.R2.H1.lean` | `0b1debcf712492bb36d69f89a06de01d6d20ac72` | `2ca4e654991437b9d724b9c3983a9e5d3030a1c0073c3a5d4c2e55f47c8fa23e` |

**Submission** [`4d41ff181f929f7840898691`](https://lefttosolve.com/api/submissions/4d41ff181f929f7840898691), receipt entry #45012: [`Erdos1049.erdos_1049.R1.H2.R1.H1`](https://lefttosolve.com/p/Erdos1049.erdos_1049.R1.H2.R1.H1) — comparison proof of the divisor Lambert-series tail bound 0 ≤ R ≤ (N+1)r^(N+1)/(1-r)^2.

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/Erdos1049.erdos_1049.R1.H2.R1.H1.lean` | `830400b00737cbdacdede905c276056aa637ef25` | `f4ebda72ba5d6c6e015be134bf53c23e6e93f55489845203f122950809da3d40` |

**Submission** [`ced3eed9dcd2f1908cc0defc`](https://lefttosolve.com/api/submissions/ced3eed9dcd2f1908cc0defc), receipt entry #62942: [`PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1.H1`](https://lefttosolve.com/p/PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1.H1) — Kervaire–Milnor order bound: B_{2k} ≠ 0 via hasSum_zeta_nat, so |bP_{4k}|/2+1 ≥ 15 (own proof).

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H1.R1.H1.R1.H1.lean` | `016de9fe99ae3906b51af7289b9218b8f228a2f0` | `1781a3c20375014fb8857fd77bee326a87eb3e8fd563b47551bc2d2d8a836f48` |

**Submission** [`7657cd87e8125111246f7ddb`](https://lefttosolve.com/api/submissions/7657cd87e8125111246f7ddb), receipt entry #64651: [`Erdos64.erdos_64.R1.H1.R3.H1`](https://lefttosolve.com/p/Erdos64.erdos_64.R1.H1.R3.H1) — reuse of the merged proof of the identical sibling step Erdos64.erdos_64.R1.H1.R4.H1 (min-order cubic dyadic-cycle-free counterexample has independent-set expansion).

| File | git blob | SHA-256 |
|---|---|---|
| `proofs/Erdos64.erdos_64.R1.H1.R3.H1.lean` | `1e68dd8b444fb028e6dbcc78790b2371b7fedf10` | `826f8afdaeff57670de278650323fd6a3c21c27d281120e6c789eef202726642` |
