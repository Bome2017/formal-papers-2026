# Beyond Controlled Noise: Achieving Symmetric FHE through Dynamic Position Shifting (`arXiv:2605.15774v1`)

Lean 4 (`v4.36.0`) formalization of Mostefa Kara, *"Beyond Controlled Noise: Achieving Symmetric
FHE through Dynamic Position Shifting"* (`arXiv:2605.15774v1`), carried out entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary of Findings

All five scheme algorithms (`KeyGen`, `Enc`, `Dec`, `HAdd`, `HMul`) and all security games in
`main.tex` (`arXiv:2605.15774v1`) are mathematically well-posed and formalized on genuine
carriers (`ZMod p`, `(ZMod p)ˣ`, `ZMod n`, `Cslib.Probability.PMF`, `Cslib.Crypto.Negligible`,
`CslibFrontier.Crypto.Game`, and multi-tape Turing-machine `ComputableInPolyTime`).

- **Proved positive results**: decryption correctness, homomorphic addition and multiplication
  (§3.5.1–§3.5.2), Proposition 4 (*Unbounded Multiplicative Depth up to Plaintext Capacity*, §3.5.3),
  Assumption 1 ($\mathsf{MMA}_p$, exact advantage $0$), Assumption 2 ($\mathsf{HMP}_n$, total
  variation distance $\le 1/p + q/\Delta$, unconditionally negligible for $\Delta = 2^{2\lambda}$),
  Proposition 2 (*Exponent Hiding by Regulators*, exact information-theoretic invariance), valid
  Game 0 $\to$ Game 1 and Game 2 $\to$ Game 3 hybrid transitions, and Corollary 2 (*The Scheme is
  NOT IND-CCA Secure*, probability-$1$ malleability attack).
- **Unconditionally refuted security claims**: Theorem 1 ($\mathsf{IND\text{-}CPA}$ security),
  Corollary 1 (*Ciphertext Unlinkability*), Proposition 1 (*Hardness of Position Key Recovery*),
  and Proposition 3 (*Dual-Binding Security*) do not hold under the paper's stated assumptions and
  are unconditionally refuted via deterministic multi-tape Turing-machine polynomial-time
  (`ComputableInPolyTime`) algorithms using only the public key `pk` (see
  [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Beyond Controlled Noise: Achieving Symmetric FHE through Dynamic Position Shifting*
- **Author(s)**: Mostefa Kara
- **Copyright**: Copyright © 2026 Mostefa Kara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15774v1 (`arXiv:2605.15774v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Each refuted claim below is disproved unconditionally under standard Lean axioms on genuine
parameters satisfying all standing and local hypotheses of `arXiv:2605.15774v1`, accompanied by
non-degenerate ground and asymptotic witnesses
(`Papers.arxiv_2605_15774.witness_cryptanalysis_and_forgeries`,
`Papers.arxiv_2605_15774.witness_asymptotic_family`):

1. **Theorem 1 (*IND-CPA Security under $\mathsf{MMA}_p$ and $\mathsf{HMP}_n$*, `main.tex:383-394`, `arXiv:2605.15774v1`)**: Disproved by `Papers.arxiv_2605_15774.refute_thm_indcpa` and `Papers.arxiv_2605_15774.not_indCpa_secure` (using the deterministic zero-query `ComputableInPolyTime` adversary `Papers.arxiv_2605_15774.indCpaGuess` / `Papers.arxiv_2605_15774.indCpaAttack`, with concrete bound `Papers.arxiv_2605_15774.indCpaAttack_advantage_ge`). On the standard $\lambda$-bit prime family from `Papers.arxiv_2605_15774.PrimeFamily.exists_standard` with $\Delta = 2^{2\lambda}$, both $\mathsf{MMA}_p$ and $\mathsf{HMP}_n$ hold unconditionally against all adversaries while `indCpaAttack` achieves non-negligible advantage $\ge 1/2 - (1/q + 1/\Delta)/2$ and strictly violates $3 \cdot \mathbf{Adv}^{\mathsf{MMA}}(\mathcal{A}') + \mathbf{Adv}^{\mathsf{HMP}}(\mathcal{A}'') \ge \mathbf{Adv}^{\mathrm{IND\text{-}CPA}}_\Pi(\mathcal{A})$ for every $\lambda \ge 5$ and all adversaries $\mathcal{A}', \mathcal{A}''$.
2. **Corollary 1 (*Ciphertext Unlinkability*, `main.tex:478-484`, `arXiv:2605.15774v1`)**: Disproved by `Papers.arxiv_2605_15774.refute_cor_unlinkability` (using the deterministic `ComputableInPolyTime` distinguisher `Papers.arxiv_2605_15774.unlinkabilityGuess` and `Papers.arxiv_2605_15774.unlinkabilityGuess_advantage_ge`), which separates encryptions of the same message from encryptions of distinct messages $m_0 \ne m_1$ with advantage $\ge 1/2 - (1/q + 1/\Delta)/2$.
3. **Proposition 1 (*Hardness of Position Key Recovery*, `main.tex:493-499`, `arXiv:2605.15774v1`)**: Disproved by `Papers.arxiv_2605_15774.refute_prop_key_recovery` (using the deterministic `ComputableInPolyTime` public-key algorithm `Papers.arxiv_2605_15774.recoverPositionKeys`, with lower bound `Papers.arxiv_2605_15774.recoverPositionKeys_prob_ge`), which recovers $(p,\, k_1 \bmod p,\, k_2 \bmod p,\, k_3 \bmod p)$ from `pk` alone with probability $\ge 1 - (1/q + 1/\Delta)$ ($\ge 5/8$ for all $\lambda \ge 3$, tending to $1$) without solving DLA or factoring.
4. **Proposition 3 (*Dual-Binding Security*, `main.tex:509-515`, `arXiv:2605.15774v1`)**: Disproved by `Papers.arxiv_2605_15774.refute_prop_dual_binding_scaling` (using `Papers.arxiv_2605_15774.scalingForgery`, which negates all regulators modulo $n$, is distinct even modulo $p$ for every odd prime $p$, and preserves `HMul` bit-for-bit modulo $n$ with probability $1$) and `Papers.arxiv_2605_15774.refute_prop_dual_binding_single_pair` (using `Papers.arxiv_2605_15774.singlePairForgery`, which modifies only $(t_1, d_1)$ in $\mathbb{Z}_n^2$ by adding `recoverModulus pk` modulo $n$ and succeeds with probability $\ge 1 - (1/q + 1/\Delta)$ by `Papers.arxiv_2605_15774.recoverModulus_prob_ge`).

Downstream results not formalized (depend on refuted results): None; every compiled claim in `main.tex` (`arXiv:2605.15774v1`) is either directly proved or directly refuted above.

## Formalization Notes

All observations below concern compiled statements in `main.tex` (`arXiv:2605.15774v1`).

1. **Public-key algebraic relations and Proposition 1 wording (`main.tex:119-176`, `main.tex:383-499`)**:
   - From Algorithm 1 (`KeyGen`), the six public exponent regulators and three scalar regulators
     satisfy the exact congruences
     $$t_1 t_2 t_3 \equiv t_4 t_5 t_6 \pmod{p}$$
     (`Papers.arxiv_2605_15774.pk_factor_identity_dvd`) and
     $$k_1 \cdot (t_5 t_6 d_2) \equiv t_3, \qquad k_2 \cdot (t_4 t_5 d_3) \equiv t_1, \qquad k_3 \cdot (t_4 t_6 d_1) \equiv t_2 \pmod{p}$$
     (`Papers.arxiv_2605_15774.pk_inv_key_identities`).
   - Consequently, $\gcd(|t_1 t_2 t_3 \bmod n - t_4 t_5 t_6 \bmod n|,\, n)$ equals $p$ whenever
     $q \nmid (t_1 t_2 t_3 - t_4 t_5 t_6)$ (probability $\ge 1 - (1/q + 1/\Delta)$ over `KeyGen`,
     proved in `Papers.arxiv_2605_15774.recoverModulus_prob_ge`). Once $p$ is known, all three
     position keys $k_1, k_2, k_3 \bmod p$ are immediately computed by modular inversion
     (`Papers.arxiv_2605_15774.recoverPositionKeys_eq_of_modulus`,
     `Papers.arxiv_2605_15774.recoverPositionKeys_prob_ge`), refuting Proposition 1
     (`main.tex:493-499`) via `Papers.arxiv_2605_15774.refute_prop_key_recovery`.
   - Note on Proposition 1 wording: the introductory sentence of Section 3.3 (`main.tex:490`) states
     that it analyzes recovering $k_i, k, e_i,$ or $a_i$ *"from the public key"*, whereas the
     statement of Proposition 1 (`main.tex:494`) literally says *"from the secret key"* (reflecting
     its proof's focus on $k_i \bmod n$ in `sk`). Because `recoverPositionKeys` recovers
     $(p, k_1 \bmod p, k_2 \bmod p, k_3 \bmod p)$ from `pk` alone—and a fortiori from `(sk, pk)`—it
     refutes both readings.
   - Moreover, even without factoring $n$, the public-key linear functional
     $$S(\mathit{pk}, \mathbf{c}) := c_1 t_4 t_5 d_2 t_2 t_6 + c_2 t_4 t_6 d_3 t_3 t_5 + c_3 t_5 t_6 d_1 t_1 t_4$$
     satisfies $S(\mathit{pk}, \mathbf{c}) \equiv \mathsf{Dec}(\mathit{sk}, \mathbf{c}) \cdot (t_1 t_2 t_3) \pmod{p}$
     (`Papers.arxiv_2605_15774.evalLinearForm_mod_p`), so $p \mid S(\mathit{pk}, \mathbf{c}) \iff \mathsf{Dec}(\mathbf{c}) = 0$
     (`Papers.arxiv_2605_15774.p_dvd_evalLinearForm_iff`). This yields zero-query
     `ComputableInPolyTime` attacks on IND-CPA
     (`Papers.arxiv_2605_15774.indCpaAttack_advantage_ge`,
     `Papers.arxiv_2605_15774.not_indCpa_secure`, `Papers.arxiv_2605_15774.refute_thm_indcpa`)
     and Unlinkability (`Papers.arxiv_2605_15774.unlinkabilityGuess_advantage_ge`,
     `Papers.arxiv_2605_15774.refute_cor_unlinkability`) that succeed on every key pair. In the
     paper's Game 1 $\to$ Game 2 hybrid step (`main.tex:419-440`), the reduction invokes
     $\mathsf{MMA}_p$ on $k_i$ without accounting for the fact that the public evaluation key
     $\mathit{pk}$ already determines $(k_1, k_2, k_3) \bmod p$ algebraically (while the
     Game 0 $\to$ Game 1 and Game 2 $\to$ Game 3 transitions are valid and proved in
     `Papers.arxiv_2605_15774.game0_eq_game1` and `Papers.arxiv_2605_15774.game2_eq_game3`).
2. **Sampling domain of $k$ and scalars $a_1, \dots, b_3$ in `KeyGen` (`main.tex:130, 140, 315` and Proposition 2, `main.tex:501-507`)**:
   - Algorithm 1 (`main.tex:130, 140`) and Section 3.1 (`main.tex:315`) write that the secret base
     $k$ and coefficient scalars $a_1, a_2, a_3, b_1, b_2, b_3$ are sampled from $[R_1, R_2)$, even
     though Algorithm 1 immediately takes modular inverses $a_i^{-1}, b_i^{-1} \bmod p$ and integer
     powers $k^{e_i - 2e_j} \bmod p$, which are undefined whenever a sampled integer is divisible by
     $p$ (a positive-probability event for $\Delta = R_2 - R_1 \ge 2^\lambda$).
   - In `Papers/arxiv_2605_15774/Defs.lean` (`KeyRandomness` and `ScalarNoiseRandomness`), $k$ and
     $a_1, a_2, a_3, b_1, b_2, b_3$ are instead sampled uniformly from the multiplicative group
     $(\mathbb{Z}/p\mathbb{Z})^\times$ (`(ZMod P.p)ˣ`), while the exponents $e_1, e_2, e_3$ and all
     masking noises $r$ remain sampled uniformly from $[R_1, R_2)$. This minimal repair makes
     Algorithm 1 total and well-defined for all parameters, and strengthens Proposition 2 (*Exponent
     Hiding by Regulators*) to exact information-theoretic distributional invariance
     (`Papers.arxiv_2605_15774.single_regulator_perfect_hiding`,
     `Papers.arxiv_2605_15774.regulators_perfect_exponent_hiding`), strictly stronger than
     computational hiding under DLA.
3. **Dual-binding boundary (`main.tex:509-515`)**:
   - Proposition 3 claims no PPT adversary can forge $(t_i^*, d_i^*) \ne (t_i, d_i)$ preserving valid
     homomorphic multiplication without solving DLA. Negating all regulators modulo $n$
     (`Papers.arxiv_2605_15774.scalingForgery`) preserves `HMul` bit-for-bit modulo $n$ with
     probability $1$ and changes every regulator modulo $p$ for every odd prime $p$
     (`Papers.arxiv_2605_15774.refute_prop_dual_binding_scaling`). Additionally, shifting
     $(t_1, d_1)$ by $p = \mathsf{recoverModulus}(\mathit{pk})$ modulo $n$
     (`Papers.arxiv_2605_15774.singlePairForgery`) modifies only a single pair in $\mathbb{Z}_n^2$
     and preserves exact `HMul` decryption
     (`Papers.arxiv_2605_15774.refute_prop_dual_binding_single_pair`).
   - Conversely, if only $(t_3, d_1)$ are changed while the partner regulator $t_6$ and all other
     regulators are held fixed modulo $p$, preserving exact `HMul` decryption forces
     $d_1^* \equiv d_1 \pmod{p}$ and $t_3^* \equiv t_3 \pmod{p}$ purely algebraically (via linear
     cancellation on two probe ciphertext pairs, not via DLA), proved in
     `Papers.arxiv_2605_15774.fixed_partner_uniqueness_mod_p`.
4. **Unconditional status of Assumptions 1 and 2 (`main.tex:328-358`)**:
   - For Assumption 1 ($\mathsf{MMA}_p$, `main.tex:328-338`), multiplying any fixed $k_i \in \mathbb{Z}_p^*$
     by a uniform $m_i \in \mathbb{Z}_p^*$ produces the exact uniform distribution on $\mathbb{Z}_p^*$,
     so $\mathbf{Adv}^{\mathsf{MMA}} = 0$ unconditionally (`mmaRealPMF_eq_mmaIdealPMF`,
     `mmaAdvantage_eq_zero`, `mma_holds_unconditionally`).
   - For Assumption 2 ($\mathsf{HMP}_n$, `main.tex:344-358`), the total variation distance between
     $(x + r p) \bmod n$ and $\mathrm{Uniform}(\mathbb{Z}_n)$ is bounded by $1/p + q/\Delta$
     (`dist_hmpRealPMF_hmpIdealPMF_le`). Choosing $\Delta = 2^{2\lambda}$ with $\lambda$-bit primes
     $p, q$ (`PrimeFamily.exists_standard`) makes $\mathsf{HMP}_n$ hold unconditionally against all
     adversaries (`hmp_holds_unconditionally`), enabling the unconditional refutation of Theorem 1
     without assuming any unproven hardness conjecture.
5. **Section 3.6.1–3.6.2 (KPA / Linear Fragment Relations, `main.tex:585-653`)**:
   - In Section 3.6.1, three encryptions of $0$ satisfy $\sum_j c_{ij} k_j^{-1} \equiv 0 \pmod{p}$,
     so the $3 \times 3$ ciphertext matrix has determinant $0 \bmod p$
     (`Papers.arxiv_2605_15774.kpa_three_zero_det_mod_p`). Similarly, four arbitrary known
     plaintext-ciphertext pairs satisfy the $4 \times 4$ determinant identity
     $\det[C \mid \mathbf{m}] \equiv 0 \pmod{p}$
     (`Papers.arxiv_2605_15774.kpa_four_ciphertexts_det_mod_p`), and any three pairs with
     invertible $3 \times 3$ matrix $C \bmod p$ recover $(k_1^{-1}, k_2^{-1}, k_3^{-1}) \bmod p = C^{-1} \mathbf{m}$
     (`Papers.arxiv_2605_15774.kpa_linear_recovery`).
6. **Algorithm 2 vs. Section 3.1 notation for $m_3$ (`main.tex:190` vs. `main.tex:314`)**:
   - Algorithm 2 writes $m_3 \leftarrow (m - m_1 - m_2) \bmod n$ whereas Section 3.1 writes
     $m_3 := (m - m_1 - m_2) \bmod p$. Since $p \mid n$, both yield the identical residue in
     $\mathbb{Z}_p$ (`Papers.arxiv_2605_15774.alg2_m3_mod_n_congr_mod_p`).
7. **Non-degenerate ground and asymptotic witnesses**:
   - `Papers.arxiv_2605_15774.witness_correctness_and_fhe`,
     `Papers.arxiv_2605_15774.witness_recoverModulus_eq_11`,
     `Papers.arxiv_2605_15774.witness_cryptanalysis_and_forgeries` (on concrete parameters
     $p = 11, q = 13, n = 143, R_1 = 1, R_2 = 11$), and
     `Papers.arxiv_2605_15774.witness_asymptotic_family` (on a standard Bertrand `PrimeFamily`)
     jointly instantiate all hypotheses of the proved and refuted results.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2605_15774.lean` | Root umbrella re-exporting all six submodules |
| `Papers/arxiv_2605_15774/Defs.lean` | `Params`, `PrimeFamily`, randomness spaces, key/ciphertext types, bit encodings, Algorithms 1–5 (`keyGen`, `enc`, `dec`, `hadd`, `hmul`) |
| `Papers/arxiv_2605_15774/Correctness.lean` | Decryption correctness, `HAdd`/`HMul` correctness (§3.5.1–§3.5.2), `ArithCircuit`, and Proposition 4 (*Unbounded Multiplicative Depth*, §3.5.3) |
| `Papers/arxiv_2605_15774/AssumptionsAndHiding.lean` | Unconditional proofs of $\mathsf{MMA}_p$ (Assumption 1), $\mathsf{HMP}_n$ (Assumption 2), Proposition 2 (*Exponent Hiding*), and valid Games 0$\to$1 and 2$\to$3 |
| `Papers/arxiv_2605_15774/Cryptanalysis.lean` | Public-key algebraic identities, `ComputableInPolyTime` attack algorithms (`recoverPositionKeys`, `indCpaGuess`, `unlinkabilityGuess`, `scalingForgery`, `singlePairForgery`), and §3.6 KPA/linear-algebraic results |
| `Papers/arxiv_2605_15774/SecurityRefutations.lean` | IND-CPA game, refutations of Theorem 1, Corollary 1, Proposition 1, and Proposition 3 (with algebraic boundary), and proof of Corollary 2 (IND-CCA2 insecurity) |
| `Papers/arxiv_2605_15774/Witnesses.lean` | Concrete intended-domain ground witnesses ($p = 11, q = 13, n = 143$) and joint asymptotic family witness |

## Source-to-Lean Map

All declarations live in `namespace Papers.arxiv_2605_15774`.

| Compiled Source Item (`main.tex`) | Status | Lean Declaration(s) |
| :--- | :--- | :--- |
| Algorithm 1: `KeyGen` (`main.tex:119-176`) | Formalized | `keyGenOfExponents`, `keyGen`, `keyGenPMF`, `keyGenPMFOfExponents` |
| Algorithm 2: `Enc` (`main.tex:182-201`) | Formalized | `enc`, `encPMF`, `alg2_m3_mod_n_congr_mod_p` |
| Algorithm 3: `Dec` (`main.tex:207-223`) | Formalized | `decNat`, `dec`, `dec_enc`, `dec_enc_keyGen`, `decNat_enc_of_lt` |
| Algorithm 4: `HAdd` (`main.tex:229-242`) & §3.5.1 (`main.tex:542-545`) | Proved | `hadd`, `dec_hadd`, `dec_hadd_enc` |
| Algorithm 5: `HMul` (`main.tex:248-277`) & §3.5.2 (`main.tex:546-562`) | Proved | `hmul`, `hmul_pos1_mod_p`, `hmul_pos2_mod_p`, `hmul_pos3_mod_p`, `dec_hmul`, `dec_hmul_enc` |
| Assumption 1: $\mathsf{MMA}_p$ (`main.tex:328-338`) | Proved | `mmaRealPMF`, `mmaIdealPMF`, `mmaAdvantage`, `mmaRealPMF_eq_mmaIdealPMF`, `mmaAdvantage_eq_zero`, `mma_holds_unconditionally` |
| Assumption 2: $\mathsf{HMP}_n$ (`main.tex:344-358`) | Proved | `hmpRealPMF`, `hmpIdealPMF`, `hmpAdvantage`, `dist_hmpRealPMF_hmpIdealPMF_le`, `hmpAdvantage_le`, `hmp_holds_unconditionally` |
| Definition: IND-CPA Game (`main.tex:370-379`) | Formalized | `IndCpaAdversary`, `indCpaKeyGame`, `indCpaGame`, `indCpaAdvantage` |
| Theorem 1: IND-CPA Security (`main.tex:383-394`) | Refuted | `refute_thm_indcpa`, `not_indCpa_secure`, `indCpaAttack_advantage_ge`, `computableInPolyTime_indCpaGuess` (valid hybrids: `game0_eq_game1`, `game2_eq_game3`) |
| Corollary 1: Ciphertext Unlinkability (`main.tex:478-484`) | Refuted | `refute_cor_unlinkability`, `unlinkabilityGuess_advantage_ge`, `computableInPolyTime_unlinkabilityGuess` |
| Proposition 1: Position Key Recovery (`main.tex:493-499`) | Refuted | `refute_prop_key_recovery`, `recoverPositionKeys_prob_ge`, `recoverModulus_prob_ge`, `computableInPolyTime_recoverPositionKeys` |
| Proposition 2: Exponent Hiding (`main.tex:501-507`) | Proved | `single_regulator_perfect_hiding`, `regulators_perfect_exponent_hiding` |
| Proposition 3: Dual-Binding Security (`main.tex:509-515`) | Refuted | `refute_prop_dual_binding_scaling`, `refute_prop_dual_binding_single_pair`, `scalingForgery_preserves_hmul`, `fixed_partner_uniqueness_mod_p` |
| Corollary 2: Not IND-CCA Secure (`main.tex:526-532`) | Proved | `cca2DecOracle`, `indCca2MalleabilityGame`, `hadd_enc_zero_ne`, `cor_not_ind_cca2_prob_one`, `cor_not_ind_cca2` |
| Proposition 4: Unbounded Multiplicative Depth (`main.tex:566-575`) | Proved | `ArithCircuit`, `dec_evalCiphertext`, `decNat_evalCiphertext_of_lt`, `prop_unbounded_multiplicative_depth` |
| §3.6.1–3.6.2: KPA / Linear Fragment Analysis (`main.tex:585-653`) | Analyzed | `kpa_three_zero_det_mod_p`, `kpa_four_ciphertexts_det_mod_p`, `kpa_linear_recovery` |
| Non-degenerate Witnesses | Verified | `witness_recoverModulus_eq_11`, `witness_correctness_and_fhe`, `witness_cryptanalysis_and_forgeries`, `witness_asymptotic_family` |

## Upstream Libraries Reused

- `Cslib`: `Cslib.Crypto.Negligible`, `Cslib.Probability.PMF`, `Cslib.Probability.StatisticalDistance`
- `CslibFrontier`: `CslibFrontier.Crypto.Game`, `CslibFrontier.Crypto.Negligible.{Basic,Dyadic}`, `CslibFrontier.Probability.PMF.{Uniform,Map}`, `CslibFrontier.Computability.Machines.Turing.MultiTape.{Basic,PolyTime,PolyTime.Nat.Binary,PolyTime.Nat.BinaryDiv,PolyTime.Nat.Gcd}`
- `Mathlib`: `ZMod`, `ZMod.chineseRemainder`, `Nat.exists_prime_lt_and_le_two_mul` (Bertrand's postulate), `Matrix.det`, `Finset`, `Filter`
