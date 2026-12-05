# Withdrawability in Fiat–Shamir with Aborts Constructions

Lean 4 formalization of Ramses Fernandez-Valencia, *"Withdrawability in Fiat-Shamir with aborts
constructions"* (`arXiv:2607.05831`).

All definitions, security games, black-box reductions, concrete ML-DSA parameter calculations,
counterexamples, sharp repairs, and joint-hypothesis non-vacuity witnesses are formalized under
`namespace Papers.arxiv_2607_05831` and verified unconditionally under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Withdrawability in Fiat-Shamir with aborts constructions*
- **Author(s)**: Ramses Fernandez-Valencia
- **Copyright**: Copyright © 2026 Ramses Fernandez-Valencia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05831 (`arXiv:2607.05831`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2607_05831.lean` | Umbrella module re-exporting all 9 submodules. |
| `Papers/arxiv_2607_05831/Defs.lean` | Sections 2.1–2.3 (Definitions 1–10, Algorithms 1–7) and Section 3.1 abstract framework (Algorithms 9–13, Assumption 1). |
| `Papers/arxiv_2607_05831/Unforgeability.lean` | Lemma 1 (`lem:zk`) and Theorem 2 (`thm:unforge`) with explicit black-box reduction `unforgeReduction`. |
| `Papers/arxiv_2607_05831/Withdrawability.lean` | Theorem 3 (`thm:withdraw`) in the lazy ROM (`publicCore_withdraw_le`) and fresh-challenge model (`publicCore_withdraw_overwrite_le`). |
| `Papers/arxiv_2607_05831/DilithiumInstantiation.lean` | Section 3.2 no-hint Dilithium / ML-DSA instantiation (Algorithms 14–19), Lemma 2 (`lem:perfectzk`), Remarks 6–7 (`rem:sym`, `rem:rr`), Table 1 (`ML-DSA-44/65/87`), and Corollary 1 (`cor:concrete`). |
| `Papers/arxiv_2607_05831/SDVS.lean` | Section 3.3 SDVS algorithms (Algorithms 20–23), `BitEncoding` serialization, Proposition 1 correctness and single-signature pseudorandomness. |
| `Papers/arxiv_2607_05831/SDVSWithdraw.lean` | Proposition 1 Bullet 2a (third-party withdrawability via multi-signature hybrid argument, zero `2^(-α)` term). |
| `Papers/arxiv_2607_05831/SDVSEuf.lean` | Proposition 1 Bullet 2b (sharp designated-verifier withdrawability repairs) and Bullet 3 (SDVS EUF-CMA-ic reduction). |
| `Papers/arxiv_2607_05831/Counterexample.lean` | Two standard-Lean-axioms disproofs of the zero-collision designated-verifier withdrawability bound claimed in Proposition 1 (`main.tex:739,764`). |
| `Papers/arxiv_2607_05831/Witnesses.lean` | Concrete non-degenerate joint-hypothesis non-vacuity witnesses for every headline theorem and counterexample. |

## Main Results

All results below are mapped 1:1 from compiled `main.tex` into
`namespace Papers.arxiv_2607_05831`. Upstream cryptographic primitives and probability tools are
reused directly from `Cslib` (`Cslib.Crypto.Primitives.PRG.{Defs,Basic}`,
`Cslib.Probability.{PMF,StatisticalDistance}`), `CslibFrontier`
(`CslibFrontier.Crypto.Computational.{Encryption.Scheme,LWE.Module,MLDSA.Basic,SIS.Module}`,
`CslibFrontier.Crypto.Game`, `CslibFrontier.Languages.Probabilistic.{Oracle.QueryCount,RandomOracle}`,
`CslibFrontier.Probability.{IID,StatisticalDistance.CloseTo}`), and `Mathlib`.

| Source Item (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2607_05831` |
| :--- | :--- |
| §2.1 Notation (`L130–145`): $\bmod^{\pm}$, $\lVert\cdot\rVert_\infty$, $B_h$ | `posMod`, `centeredMod`, `polyInfNorm`, `vecInfNorm`, `MemShortVec`, `ChallengeSet`, `card_challengeSet_eq` |
| Def. 1 (`def:ws`, `L157–166`) & Def. 2 (`def:correct`, `L168–174`) | `WithdrawableScheme`, `WithdrawableScheme.correctnessGame`, `WithdrawableScheme.CorrectWithin` |
| Def. 3 (`def:euf`, `L176–178`) & Algs. 1–4 (`alg:corrupt`–`alg:euf-exp`, `L180–231`) | `EufCoreReq`, `EufIcSpec`, `EufIcAdversary`, `eufIcHandler`, `eufCmaIcGame`, `eufCmaIcAdv` |
| Def. 4 (`def:withdraw`, `L238–240`) & Algs. 5–6 (`alg:withdraw-oracle`–`alg:withdraw-exp`, `L242–269`) | `WithdrawSpec`, `WithdrawAdversary`, `withdrawHandler`, `withdrawGame`, `withdrawAdv` |
| Def. 5 (`def:ds-euf`, `L278–287`) | `BaseROMSigScheme`, `BaseEufSpec`, `BaseEufAdversary`, `baseEufCmaGame`, `baseEufCmaAdv` |
| Defs. 6–7 (`def:dvs`, `def:nontrans`, `L289–306`) & Alg. 7 (`alg:nontrans`, `L308–324`) | `DVSScheme`, `NonTransAdversary`, `nonTransGame`, `nonTransAdv` |
| Defs. 8–10 (`def:mlwe`, `def:msis`, `def:stmsis`, `L333–360`) | `mlweAdvantage`, `HnfMSISSolution`, `hnfMSISAdvantage`, `SelfTargetMSISWin`, `selfTargetMSISAdvantage` |
| Algs. 9–13 (`alg:abs-keygen`–`alg:abs-cverify`, `L399–452`) & Assump. 1 (`ass:entropy`, `L456–458`) | `FullPK`, `FullSK`, `CoreHashQuery`, `CoreTranscript`, `PublicCoreScheme`, `PublicCoreScheme.wSignLazy`, `PublicCoreScheme.confirmPub`, `PublicCoreScheme.cVerifyPub`, `PublicCoreScheme.HasCommitmentMinEntropy`, `PublicCoreScheme.HasWitnessFreeSim` |
| Lemma 1 (`lem:zk`, `L464–471`): witness-free simulatability / naHVZK | `orRealTranscript`, `orSimTranscript`, `witness_free_sim_closeTo`, `witness_free_sim_closeTo_swap` |
| Theorem 2 (`thm:unforge`, `L473–504`): EUF-CMA-ic of abstract public core | `unforgeReduction`, `unforgeReduction_signQueries_le`, `publicCore_eufCmaIc_le` |
| Theorem 3 (`thm:withdraw`, `L510–540`): withdrawability of abstract public core | `publicCore_withdraw_le`, `publicCore_withdraw_overwrite_le` |
| Algs. 14–19 (`alg:dilithium`–`alg:dil-cverify`, `L552–641`) | `DilithiumValid`, `IsShortSecret`, `DilCoreSig`, `dilKeyGenComp`, `dilBaseSig`, `dilWSVerifyPub`, `dilSimComp`, `dilWSignRealFresh`, `dilithiumPublicCore` |
| Remark 6 (`rem:sym`, `L612–614`) & Remark 7 (`rem:rr`, `L643–645`) | `dil_wSign_symm`, `dilWSVerifyPub_correct`, `dilBaseSig_verify_sign` |
| Lemma 2 (`lem:perfectzk`, `L650–656`): perfect naHVZK for no-hint Dilithium | `dil_perfect_naHVZK`, `dilithiumPublicCore_hasWitnessFreeSim` |
| Table 1 (`L660–670`): NIST ML-DSA-44/65/87 parameters & entropy bounds | `dilithiumValid_mldsa44`, `dilithiumValid_mldsa65`, `dilithiumValid_mldsa87`, `table1_mldsa44_entropy`, `table1_mldsa65_entropy`, `table1_mldsa87_entropy` |
| Corollary 1 (`cor:concrete`, `L672–679`): concrete Dilithium security | `dilithium_concrete_unforge`, `dilithium_concrete_withdraw`, `dilithium_concrete_withdraw_overwrite` |
| Algs. 20–23 (`alg:sdvs-wsign`–`alg:sdvs-cverify`, `L691–728`) | `BitEncoding`, `SDVSSig`, `SDVSConfirmToken`, `sdvsEncryptCore`, `sdvsWSignStep`, `sdvsWSVerify`, `sdvsConfirm`, `sdvsCVerify` |
| Prop. 1 (`prop:sdvs`, `L734–771`) Part 1: SDVS correctness | `PkeDecErrorBounded`, `pke_correct_decError_zero`, `sdvs_wsVerify_correct`, `sdvs_confirm_cVerify_correct` |
| Prop. 1 (`prop:sdvs`, `L737,757`) Part 2: single-signature pseudorandomness | `PkePrAdversary`, `pkePrAdv`, `sdvsSinglePkeLeftRed`, `sdvsSinglePkeRightRed`, `sdvsSinglePrgRed`, `sdvs_single_sig_pseudorandom` |
| Prop. 1 (`prop:sdvs`, `L738–739,759–762`) Part 2a: third-party withdrawability | `sdvsThirdPartyWithdrawGame`, `sdvsThirdPartyWithdrawAdv`, `sdvsWithdrawPkeLeftRed`, `sdvsWithdrawPkeRightRed`, `sdvsWithdrawPrgRed`, `sdvs_withdraw_third_party_concrete`, `sdvs_withdraw_third_party` |
| Prop. 1 (`prop:sdvs`, `L739,764`) Part 2b: designated-verifier withdrawability (disproofs & sharp repairs) | `sdvs_dv_withdraw_zero_collision_counterexample`, `dilithium_lazy_withdraw_counterexample`, `sdvs_withdraw_designated_verifier_repaired`, `sdvs_withdraw_designated_verifier_fresh` |
| Prop. 1 (`prop:sdvs`, `L740,766–770`) Part 3: SDVS EUF-CMA-ic | `SDVSOpenedSig`, `sdvsPublicCore`, `sdvsEufCmaIcGame`, `sdvsEufCmaIcAdv`, `sdvsEufToCore`, `sdvs_eufCmaIc_le` |
| Non-vacuity witnesses (all headline results & counterexamples) | `witness_lemma1_witness_free_sim`, `witness_theorem2_unforge`, `witness_theorem3_withdraw`, `witness_dilithium_section32`, `witness_sdvs_prop1_correctness_and_third_party`, `witness_sdvs_prop1_dv_and_euf`, `witness_counterexamples_concrete` |

*Scope note on background Theorem 1 (`thm:lyu`, `main.tex:393–395`)*: Theorem 1 restates without
proof an external result of Lyubashevsky (2009, Theorem 2) for the textbook Fiat–Shamir-with-aborts
signature scheme (Algorithm 8 / `alg:fswa`) as historical motivation; no subsequent proof in
`arXiv:2607.05831` invokes `thm:lyu` (the unforgeability proof in Theorem 2 reduces generically to
an abstract EUF-CMA outer signature scheme `BaseROMSigScheme`). Accordingly, `thm:lyu` is not
introduced as an axiom and all original results of the paper are proved under standard Lean axioms.

## Formalization Notes

1. **Proposition 1, Bullet 2 (Designated-Verifier Withdrawability without Freshness Term; `main.tex:739,764`, `arXiv:2607.05831`)**:
   - *Observation*: Proposition 1 (`prop:sdvs`, `main.tex:739` and proof `main.tex:764`) states that
     against a designated-verifier adversary holding the full verifier secret key $sk_v$ (including
     $dk_v$), the withdrawability bound in the honest random oracle model is
     $\tfrac{1}{2} + (q_W + 1)\varepsilon_{\mathrm{zk}}$—equaling exactly $\tfrac{1}{2}$ for the
     no-hint Dilithium instantiation—with no $2^{-\alpha}$ collision term, arguing that the two real
     signing distributions $\mathsf{WSign}^{\mathsf{pub}}(\cdot, sk_0, \pi)$ and
     $\mathsf{WSign}^{\mathsf{pub}}(\cdot, sk_1, \pi)$ are identical under a fixed honest random
     oracle $H_M$.
   - *Counterexamples (under standard Lean axioms)*:
     - `Papers.arxiv_2607_05831.sdvs_dv_withdraw_zero_collision_counterexample`: on a valid
       no-hint Dilithium parameter set (`ceParams`: $n=1, k=l=1, q=19, \eta=1, \tau=1, \gamma_1=3, \gamma_2=3, \beta=1$, satisfying `DilithiumValid ceParams` and exact `ce_perfect_naHVZK` with $\varepsilon_{\mathrm{zk}}=0$), running literal Algorithm 16 (`alg:dil-wsign`) followed by Algorithm 20 (`alg:sdvs-wsign`) for **every** fixed random oracle $H$, **every** perfectly correct PKE `E`, **every** PRG `G`, and **every** fixed-length bit serialization `BitEncoding (DilCoreSig ceParams) L`, a zero-query ($q_W = 0, q_{H_M} = 0$) designated-verifier adversary achieves exact winning probability $61/120 > 1/2$. Conditioned on a fixed oracle $H$, the rejection probability of the real branch depends on the value of $H(w_s, w_v)$ whereas the simulated branch's acceptance does not, breaking exact symmetry unless the oracle output at $(w_s, w_v)$ is freshly independent of the commitment draw. This theorem is concretely instantiated in `Papers.arxiv_2607_05831.witness_counterexamples_concrete` using a 2-bit-key XOR PKE `witPKE`, expanding PRG `witPRG11`, and 11-bit `witDilCoreBitEnc`.
     - `Papers.arxiv_2607_05831.dilithium_lazy_withdraw_counterexample`: in the lazy-ROM model
       (`PublicCoreScheme.wSignLazy`) with exact `HasWitnessFreeSim 0`, a single Stage-1 $H_M$ query
       ($q_W = 0, q_{H_M} = 1$) gives exact advantage $41/80 > 1/2$ directly on `withdrawAdv`.
   - *Sharp repairs*:
     - **Third-party withdrawability (unchanged)**: `Papers.arxiv_2607_05831.sdvs_withdraw_third_party`
       proves the paper's exact bound $\tfrac{1}{2} + (q_W + 1)(2\varepsilon_{\mathrm{pr}} + \varepsilon_{\mathrm{prg}})$
       with **no** $2^{-\alpha}$ term when the adversary does not hold $dk_s$ or $dk_v$.
     - **Designated-verifier withdrawability in the honest lazy ROM**:
       `Papers.arxiv_2607_05831.sdvs_withdraw_designated_verifier_repaired` proves
       $\tfrac{1}{2} + (q_W + 1)\varepsilon_{\mathrm{zk}} + (q_W + 1)(q_{H_M} + q_W + 1)/2^{\alpha}$,
       restoring the freshness-collision term from Theorem 3 (negligible for NIST ML-DSA-44/65/87,
       where Table 1 establishes $\alpha \ge 256$).
     - **Designated-verifier withdrawability in the fresh-challenge model**:
       `Papers.arxiv_2607_05831.sdvs_withdraw_designated_verifier_fresh` recovers the exact
       zero-collision bound $\tfrac{1}{2} + (q_W + 1)\varepsilon_{\mathrm{zk}}$ (equaling
       $\tfrac{1}{2}$ when $\varepsilon_{\mathrm{zk}} = 0$) whenever each signing call evaluates
       $H_M$ at a fresh point.

2. **Proposition 1, Correctness Bookkeeping (`main.tex:755`, `arXiv:2607.05831`)**:
   - In the combined correctness experiment (`def:correct`, checking both `WSVerify` and
     `Confirm`/`CVerify`), `sdvs_confirm_cVerify_correct` tracks both invocations of
     `WSVerify^{pub}`, obtaining failure probability at most
     $2\delta_{\mathrm{PKE}} + 2\delta_{\mathrm{core}} + \delta_{\mathrm{Sign}}$. For no-hint
     Dilithium, $\delta_{\mathrm{core}} = 0$ (`dilWSVerifyPub_correct`), so this simplifies
     identically to $2\delta_{\mathrm{PKE}} + \delta_{\mathrm{Sign}}$.

3. **Fixed-Length Bit Serialization (`BitEncoding CoreSig L`)**:
   - In Algorithms 20–23 (`main.tex:691–728`), the core signature $\rho$ is masked via
     $C = \rho \oplus G(K) \in \{0,1\}^L$. For lattice instantiations such as no-hint Dilithium /
     ML-DSA, $|\mathrm{DilCoreSig}|$ is divisible by the odd prime modulus $q$ and hence is not a
     power of $2$. Modeling serialization as an injective fixed-length `BitEncoding CoreSig L`
     (`encode : CoreSig → (Fin L → Bool)` with partial inverse `decode : (Fin L → Bool) → Option CoreSig`
     satisfying `decode (encode ρ) = some ρ`) preserves every proof in Proposition 1 while making
     the Dilithium instantiation genuinely inhabited (for example, `witDilCoreBitEnc` with
     $1444 \le 2^{11}$).
