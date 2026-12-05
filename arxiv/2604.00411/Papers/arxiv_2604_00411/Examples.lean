module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengzhen Ke, Liang Feng Zhang, Huaxiong
   Wang, Li-Ping Wang, "Efficient DPF-based Error-Detecting Information-Theoretic Private
   Information Retrieval Over Rings", arXiv:2604.00411 (v1), https://arxiv.org/abs/2604.00411v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_00411.MBitScheme
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete itDPF Instantiations, Joint Non-Vacuity, and Errata Counterexamples

This module provides concrete, axiom-free instantiations of the `ringEDPIR` and `mBitRingEDPIR`
frameworks from `arXiv:2604.00411v1` together with compiling counterexamples for the documented
statement discrepancies:

1. **Additive-sharing itDPF (`additiveSharingDPF`)**: For any `1 ≤ ℓ`, `n : ℕ`, and finite
   additive commutative group `G`, sampling `ℓ - 1` uniform random functions `Fin n → G` for
   servers `0, ..., ℓ - 2` and setting server `ℓ - 1`'s key to `f - ∑ j, k_j` yields a
   correct (`additiveSharingDPF_isCorrect`) and perfectly `(ℓ - 1)`-private
   (`additiveSharingDPF_isPerfectPrivate`) `ℓ`-server itDPF scheme.
2. **Joint non-vacuity on genuine prime-power rings (`τ ≥ 2`)**:
   - `ringEDPIR_zmod8_nonvacuity`: `ringEDPIR (additiveSharingDPF 4 5 (ZMod (2 ^ 3)))` (`p = 2,
     τ = 3, ℓ = 4, t = 3, n = 5`) simultaneously satisfies `IsCorrect`, `IsPerfectPrivate 3`,
     `IsVerifiable 3 (4⁻¹)`, and `commComplexity lam = 4 * (5 * 3 + 3)`.
   - `ringEDPIR_zmod9_nonvacuity`: `ringEDPIR (additiveSharingDPF 4 5 (ZMod (3 ^ 2)))` (`p = 3,
     τ = 2, ℓ = 4, t = 3, n = 5`) simultaneously satisfies `IsCorrect`, `IsPerfectPrivate 3`,
     and `IsVerifiable 3 (6⁻¹)`.
3. **Statistical-privacy verifiability slack counterexample (`biasedTwoServerDPF`)**:
   - `biasedTwoServerDPF` is a `2`-server, `1`-bit itDPF over `ZMod 3` with key space
     `Fin 2 × ZMod 3` that leaks the secret payload `f 0 = 1` vs `f 0 = 2` with statistical
     distance `ε` (`0 < ε ≤ 1 / 3`) to server `0`.
   - `statisticalPrivacy_verifiability_slack_counterexample` proves that
     `¬ (ringEDPIR (biasedTwoServerDPF ε)).IsVerifiable 1 (1 / 2)`, showing that the statistical
     distance slack `+ δ(λ)` in `ringEDPIR_isVerifiable_of_statisticallyPrivateWith` cannot be
     dropped under statistical `t`-privacy alone.
4. **Appendix A counterexamples (`zmod4_unit_linear_two_solutions`,
   `mBitRingEDPIR_not_isCorrect_of_gt`)**:
   - `zmod4_unit_linear_two_solutions` refutes the single-solution step in the proof of Lemma 2
     over `ZMod (2 ^ 2)` (`τ = 2`).
   - `mBitRingEDPIR_not_isCorrect_of_gt` refutes unrestricted `m`-bit correctness in Theorem 5
     when `2 ^ m > p ^ τ` (`m = 2, p = 2, τ = 1`).

## Main declarations

- `Papers.arxiv_2604_00411.additiveSharingDPF`
- `Papers.arxiv_2604_00411.additiveSharingDPF_isCorrect`
- `Papers.arxiv_2604_00411.additiveSharingDPF_isPerfectPrivate`
- `Papers.arxiv_2604_00411.ringEDPIR_zmod8_nonvacuity`
- `Papers.arxiv_2604_00411.ringEDPIR_zmod9_nonvacuity`
- `Papers.arxiv_2604_00411.biasedTwoServerDPF`
- `Papers.arxiv_2604_00411.biasedTwoServerDPF_isCorrect`
- `Papers.arxiv_2604_00411.biasedTwoServerDPF_isStatisticallyPrivateWith`
- `Papers.arxiv_2604_00411.biasedTwoServerDPF_isStatisticallyPrivate`
- `Papers.arxiv_2604_00411.statisticalPrivacy_verifiability_slack_counterexample`
- `Papers.arxiv_2604_00411.zmod4_unit_linear_two_solutions`
- `Papers.arxiv_2604_00411.mBitRingEDPIR_not_isCorrect_of_gt`

## Source correspondence

- `arxiv_ver.tex` (Section 3 `\label{sec:pirrv}`,
  Theorem 1 `\label{thm:correctness}`, Theorem 2 `\label{thm:privacy}`,
  Theorem 3 `\label{thm:verifiable}`, Theorem 4, and Appendix A `\label{sec:mbit}`).

## Formalization Notes

- In `\label{thm:verifiable}` (Section 3.2) and `\label{thm:verifiable2}` (Appendix A), the paper
  claims `(t, |R*|⁻¹)`-verifiability (resp. `(t, (2^m - 1) / |R*|)`-verifiability) under
  `t`-privacy without distinguishing perfect from statistical `t`-privacy.
  `statisticalPrivacy_verifiability_slack_counterexample` refutes `(1, |R*|⁻¹)`-verifiability
  under statistical `1`-privacy alone.
- In `\label{Lemma:verifiability2}` (Appendix A), the proof asserts at most `1` unit solution to
  `Δ = β · (x̂_α - x_α)` for each `x̂_α ≠ x_α`; `zmod4_unit_linear_two_solutions` gives `2` unit
  solutions over `ZMod (2 ^ 2)`.
- In `\label{thm:correctness2}` (Appendix A), correctness is stated for arbitrary `m ≥ 1` without
  `2 ^ m ≤ p ^ τ`; `mBitRingEDPIR_not_isCorrect_of_gt` refutes correctness at `m = 2, p = 2, τ = 1`.
-/

@[expose] public section

open scoped ENNReal BigOperators

namespace Papers.arxiv_2604_00411

/-! ### Additive-Sharing itDPF over Finite Additive Commutative Groups -/

section AdditiveSharing

/-- Expand `ℓ`-server additive sharing from `ℓ - 1` uniform random functions `k₀, ..., k_{ℓ-2}`
by setting the last server's key (`ℓ - 1`) to `f - ∑ j : Fin (ℓ - 1), r j`. -/
def expandAdditiveShare {ℓ n : ℕ} {G : Type*} [AddCommGroup G]
    (f : Fin n → G) (r : Fin (ℓ - 1) → (Fin n → G)) : Fin ℓ → (Fin n → G) :=
  fun j ↦ if h : j.1 < ℓ - 1 then r ⟨j.1, h⟩ else f - ∑ m : Fin (ℓ - 1), r m

private lemma expandAdditiveShare_lt {ℓ n : ℕ} {G : Type*} [AddCommGroup G]
    (f : Fin n → G) (r : Fin (ℓ - 1) → (Fin n → G)) {j : Fin ℓ} (hj : j.1 < ℓ - 1) :
    expandAdditiveShare f r j = r ⟨j.1, hj⟩ := by
  simp [expandAdditiveShare, hj]

private lemma expandAdditiveShare_last {ℓ n : ℕ} {G : Type*} [AddCommGroup G] (hℓ : 1 ≤ ℓ)
    (f : Fin n → G) (r : Fin (ℓ - 1) → (Fin n → G)) :
    expandAdditiveShare f r ⟨ℓ - 1, Nat.sub_lt hℓ Nat.zero_lt_one⟩ =
      f - ∑ m : Fin (ℓ - 1), r m := by
  simp [expandAdditiveShare]

private lemma sum_expandAdditiveShare {ℓ n : ℕ} {G : Type*} [AddCommGroup G] (hℓ : 1 ≤ ℓ)
    (f : Fin n → G) (r : Fin (ℓ - 1) → (Fin n → G)) :
    (∑ j : Fin ℓ, expandAdditiveShare f r j) = f := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  subst hm
  have hsum : (∑ j : Fin (m + 1), expandAdditiveShare f r j) =
      (∑ j : Fin m, expandAdditiveShare f r j.castSucc) +
        expandAdditiveShare f r (Fin.last m) := Fin.sum_univ_castSucc _
  have hpref : (∑ j : Fin m, expandAdditiveShare f r j.castSucc) = ∑ j : Fin m, r j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.castSucc.1 < (m + 1) - 1 := by simp [j.isLt]
    exact expandAdditiveShare_lt f r hj
  have hlast : expandAdditiveShare f r (Fin.last m) = f - ∑ j : Fin m, r j := by
    simp [expandAdditiveShare]
  rw [hsum, hpref, hlast, add_sub_cancel]

/-- Explicit bijection on `Fin (ℓ - 1) → (Fin n → G)` compensating for a target shift
`f₀ ↦ f₁` on all servers except `j₀ : Fin ℓ`. -/
private def shiftSharesForMissing {ℓ n : ℕ} {G : Type*} [AddCommGroup G]
    (f₀ f₁ : Fin n → G) (j₀ : Fin ℓ) :
    (Fin (ℓ - 1) → (Fin n → G)) ≃ (Fin (ℓ - 1) → (Fin n → G)) :=
  if hj₀ : j₀.1 < ℓ - 1 then
    { toFun := fun r m ↦ if m.1 = j₀.1 then r m + (f₁ - f₀) else r m
      invFun := fun r m ↦ if m.1 = j₀.1 then r m - (f₁ - f₀) else r m
      left_inv := fun r ↦ by
        ext m i
        by_cases hm : m.1 = j₀.1 <;> simp [hm]
      right_inv := fun r ↦ by
        ext m i
        by_cases hm : m.1 = j₀.1 <;> simp [hm] }
  else
    Equiv.refl _

private lemma expandAdditiveShare_shiftSharesForMissing {ℓ n : ℕ} {G : Type*} [AddCommGroup G]
    (f₀ f₁ : Fin n → G) (j₀ : Fin ℓ) (r : Fin (ℓ - 1) → (Fin n → G))
    {j : Fin ℓ} (hj : j ≠ j₀) :
    expandAdditiveShare f₁ (shiftSharesForMissing f₀ f₁ j₀ r) j =
      expandAdditiveShare f₀ r j := by
  by_cases hj₀ : j₀.1 < ℓ - 1
  · have hshift : ∀ m : Fin (ℓ - 1), shiftSharesForMissing f₀ f₁ j₀ r m =
        if m.1 = j₀.1 then r m + (f₁ - f₀) else r m := by
      intro m
      simp [shiftSharesForMissing, hj₀]
    by_cases hjt : j.1 < ℓ - 1
    · have hne : j.1 ≠ j₀.1 := fun heq ↦ hj (Fin.ext heq)
      rw [expandAdditiveShare_lt f₁ _ hjt, expandAdditiveShare_lt f₀ r hjt, hshift]
      simp [hne]
    · have hnotlt : ¬ j.1 < ℓ - 1 := hjt
      have hsum : (∑ m : Fin (ℓ - 1), shiftSharesForMissing f₀ f₁ j₀ r m) =
          (∑ m : Fin (ℓ - 1), r m) + (f₁ - f₀) := by
        let j₀' : Fin (ℓ - 1) := ⟨j₀.1, hj₀⟩
        have hpoint : ∀ m : Fin (ℓ - 1), shiftSharesForMissing f₀ f₁ j₀ r m =
            r m + if m = j₀' then f₁ - f₀ else 0 := by
          intro m
          rw [hshift m]
          by_cases hm : m = j₀'
          · subst hm
            simp [j₀']
          · have hm' : m.1 ≠ j₀.1 := fun heq ↦ hm (Fin.ext heq)
            simp [hm, hm']
        simp_rw [hpoint, Finset.sum_add_distrib]
        congr 1
        simp
      have hexp : expandAdditiveShare f₁ (shiftSharesForMissing f₀ f₁ j₀ r) j =
          f₁ - ∑ m : Fin (ℓ - 1), shiftSharesForMissing f₀ f₁ j₀ r m := by
        simp [expandAdditiveShare, hnotlt]
      have hexp0 : expandAdditiveShare f₀ r j = f₀ - ∑ m : Fin (ℓ - 1), r m := by
        simp [expandAdditiveShare, hnotlt]
      rw [hexp, hexp0, hsum]
      abel
  · have heq_last : j₀.1 = ℓ - 1 := by omega
    have hjt : j.1 < ℓ - 1 := by
      have hne : j.1 ≠ ℓ - 1 := fun heq ↦ hj (Fin.ext (heq.trans heq_last.symm))
      omega
    have hshift : shiftSharesForMissing f₀ f₁ j₀ r = r := by
      simp [shiftSharesForMissing, hj₀]
    rw [hshift, expandAdditiveShare_lt f₁ r hjt, expandAdditiveShare_lt f₀ r hjt]

/-- `ℓ`-server additive-sharing itDPF scheme for `1 ≤ ℓ`, database size `n`, and finite additive
commutative group `G`: `gen` samples `ℓ - 1` independent uniform functions `Fin n → G` and sets the
last server's key to `f - ∑_{j < ℓ - 1} k_j`. -/
noncomputable def additiveSharingDPF (ℓ n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (_hℓ : 1 ≤ ℓ) : ItDPFScheme ℓ n G (Fin n → G) where
  gen _ f := (PMF.uniformFintype (Fin (ℓ - 1) → (Fin n → G))).map (expandAdditiveShare f)
  eval _ k i := k i
  keyBitLen _ := n * Nat.clog 2 (Fintype.card G)

/-- Definitional unfolding of `(additiveSharingDPF ℓ n G hℓ).gen`. -/
@[simp]
theorem additiveSharingDPF_gen (ℓ n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] (hℓ : 1 ≤ ℓ)
    (lam : ℕ) (f : Fin n → G) :
    (additiveSharingDPF ℓ n G hℓ).gen lam f =
      (PMF.uniformFintype (Fin (ℓ - 1) → (Fin n → G))).map (expandAdditiveShare f) := rfl

/-- Definitional unfolding of `(additiveSharingDPF ℓ n G hℓ).eval`. -/
@[simp]
theorem additiveSharingDPF_eval (ℓ n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] (hℓ : 1 ≤ ℓ)
    (j : Fin ℓ) (k : Fin n → G) (i : Fin n) :
    (additiveSharingDPF ℓ n G hℓ).eval j k i = k i := rfl

/-- Definitional unfolding of `(additiveSharingDPF ℓ n G hℓ).keyBitLen`. -/
@[simp]
theorem additiveSharingDPF_keyBitLen (ℓ n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (hℓ : 1 ≤ ℓ) (lam : ℕ) :
    (additiveSharingDPF ℓ n G hℓ).keyBitLen lam = n * Nat.clog 2 (Fintype.card G) := rfl

/-- The additive-sharing itDPF `additiveSharingDPF ℓ n G hℓ` is correct. -/
theorem additiveSharingDPF_isCorrect (ℓ n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (hℓ : 1 ≤ ℓ) :
    (additiveSharingDPF ℓ n G hℓ).IsCorrect := by
  intro lam α β k hk i
  simp only [additiveSharingDPF_gen, PMF.mem_support_map_iff] at hk
  obtain ⟨r, _, rfl⟩ := hk
  have hsum := sum_expandAdditiveShare hℓ (pointFunction n α β) r
  have hi := congrFun hsum i
  simpa only [additiveSharingDPF_eval, Finset.sum_apply] using hi

/-- The additive-sharing itDPF `additiveSharingDPF ℓ n G hℓ` is perfectly `(ℓ - 1)`-private. -/
theorem additiveSharingDPF_isPerfectPrivate (ℓ n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
    (hℓ : 1 ≤ ℓ) :
    (additiveSharingDPF ℓ n G hℓ).IsPerfectPrivate (ℓ - 1) := by
  classical
  intro lam α₀ α₁ β₀ β₁ T hT
  have hcard_lt : T.card < (Finset.univ : Finset (Fin ℓ)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j₀, _, hj₀T⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  let f₀ : Fin n → G := pointFunction n α₀ β₀
  let f₁ : Fin n → G := pointFunction n α₁ β₁
  let e := shiftSharesForMissing f₀ f₁ j₀
  have hproj : ∀ r : Fin (ℓ - 1) → (Fin n → G),
      (fun j : T ↦ expandAdditiveShare f₁ (e r) j.1) =
        fun j : T ↦ expandAdditiveShare f₀ r j.1 := by
    intro r
    ext j i
    have hne : j.1 ≠ j₀ := fun heq ↦ hj₀T (heq ▸ j.2)
    exact congrFun (expandAdditiveShare_shiftSharesForMissing f₀ f₁ j₀ r hne) i
  ext qT
  simp only [ItDPFScheme.genMarginal_def, additiveSharingDPF_gen, PMF.map_comp, PMF.map_apply]
  rw [← e.symm.tsum_eq]
  refine tsum_congr fun r ↦ ?_
  rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  simp only [Function.comp_apply]
  have hproj' : (fun j : T ↦ expandAdditiveShare f₀ (e.symm r) j.1) =
      fun j : T ↦ expandAdditiveShare f₁ r j.1 := by
    simpa [e.apply_symm_apply] using (hproj (e.symm r)).symm
  split_ifs with h1 h2 h3
  · rfl
  · exact False.elim (h2 (h1.trans hproj'))
  · exact False.elim (h1 (h3.trans hproj'.symm))
  · rfl

end AdditiveSharing

/-! ### Joint Non-Vacuity on Genuine Prime-Power Rings (`τ ≥ 2`) -/

section NonVacuity

/-- Joint non-vacuity check on `ZMod (2 ^ 3)` (`p = 2, τ = 3, ℓ = 4, t = 3, n = 5`): `ZMod 8`
is a genuine non-field prime-power ring (`τ ≥ 2`), and `ringEDPIR (additiveSharingDPF 4 5
(ZMod (2 ^ 3)) _)` simultaneously satisfies correctness, perfect `3`-privacy, `(3, 4⁻¹)`-
verifiability, and exact communication complexity `4 * (5 * 3 + 3)`. -/
theorem ringEDPIR_zmod8_nonvacuity (lam : ℕ) :
    let dpf := additiveSharingDPF 4 5 (ZMod (2 ^ 3)) (by omega)
    let pir := ringEDPIR (p := 2) (τ := 3) dpf
    pir.IsCorrect ∧
    pir.IsPerfectPrivate 3 ∧
    pir.IsVerifiable 3 ((4 : ℝ)⁻¹) ∧
    pir.commComplexity lam = 4 * (5 * 3 + 3) := by
  intro dpf pir
  have hcorr : dpf.IsCorrect := additiveSharingDPF_isCorrect 4 5 (ZMod (2 ^ 3)) (by omega)
  have hpriv : dpf.IsPerfectPrivate 3 :=
    additiveSharingDPF_isPerfectPrivate 4 5 (ZMod (2 ^ 3)) (by omega)
  refine ⟨ringEDPIR_isCorrect (by omega) hcorr, ringEDPIR_isPerfectPrivate hpriv, ?_, ?_⟩
  · have hver := ringEDPIR_isVerifiable_of_perfectPrivate (p := 2) (τ := 3) (by omega) hcorr hpriv
    have hval : (((2 ^ 3 - 2 ^ (3 - 1) : ℕ) : ℝ)⁻¹) = (4 : ℝ)⁻¹ := by norm_num
    exact hval ▸ hver
  · rw [ringEDPIR_commComplexity (p := 2) (τ := 3) dpf (by omega) lam, additiveSharingDPF_keyBitLen,
      ZMod.card, Nat.clog_pow 2 3 (by norm_num)]

/-- Joint non-vacuity check on `ZMod (3 ^ 2)` (`p = 3, τ = 2, ℓ = 4, t = 3, n = 5`): `ZMod 9`
is an odd prime-power ring with `|(ZMod 9)ˣ| = 6`, and `ringEDPIR (additiveSharingDPF 4 5
(ZMod (3 ^ 2)) _)` simultaneously satisfies correctness, perfect `3`-privacy, and
`(3, 6⁻¹)`-verifiability. -/
theorem ringEDPIR_zmod9_nonvacuity :
    let dpf := additiveSharingDPF 4 5 (ZMod (3 ^ 2)) (by omega)
    let pir := ringEDPIR (p := 3) (τ := 2) dpf
    pir.IsCorrect ∧
    pir.IsPerfectPrivate 3 ∧
    pir.IsVerifiable 3 ((6 : ℝ)⁻¹) := by
  intro dpf pir
  have hcorr : dpf.IsCorrect := additiveSharingDPF_isCorrect 4 5 (ZMod (3 ^ 2)) (by omega)
  have hpriv : dpf.IsPerfectPrivate 3 :=
    additiveSharingDPF_isPerfectPrivate 4 5 (ZMod (3 ^ 2)) (by omega)
  refine ⟨ringEDPIR_isCorrect (by omega) hcorr, ringEDPIR_isPerfectPrivate hpriv, ?_⟩
  have hver := ringEDPIR_isVerifiable_of_perfectPrivate (p := 3) (τ := 2) (by omega) hcorr hpriv
  have hval : (((3 ^ 2 - 3 ^ (2 - 1) : ℕ) : ℝ)⁻¹) = (6 : ℝ)⁻¹ := by norm_num
  exact hval ▸ hver

end NonVacuity

/-! ### Counterexample for Statistical-Privacy Verifiability Slack -/

section Counterexample

private lemma three_mul_ofReal_div_three (x : ℝ) (_hx : 0 ≤ x) :
    (3 : ℝ≥0∞) * ENNReal.ofReal (x / 3) = ENNReal.ofReal x := by
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- Biased `2`-server `1`-bit itDPF key distribution over `ZMod 3`: server `0`'s key is a
pair `(tag, s₀) : Fin 2 × ZMod 3` and server `1`'s key is `(0, f 0 - s₀)` (so the tag is unused
by server `1`, while server `0` sees `tag = 1` with probability `ε` when `f 0 = 1` and `0`
otherwise). -/
noncomputable def biasedKeyPMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (b : ZMod 3) : PMF (Fin 2 × ZMod 3) :=
  PMF.ofFintype
    (fun k : Fin 2 × ZMod 3 ↦
      if b = 1 then
        if k.1 = 1 then ENNReal.ofReal (ε / 3) else ENNReal.ofReal ((1 - ε) / 3)
      else
        if k.1 = 0 then ENNReal.ofReal (1 / 3) else 0)
    (by
      have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
      by_cases hb : b = 1
      · simp only [hb, ↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
        have h0 : (∑ _s : ZMod 3, ENNReal.ofReal ((1 - ε) / 3)) = ENNReal.ofReal (1 - ε) := by
          simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
          exact three_mul_ofReal_div_three (1 - ε) (sub_nonneg.mpr hε1)
        have h1 : (∑ _s : ZMod 3, ENNReal.ofReal (ε / 3)) = ENNReal.ofReal ε := by
          simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
          exact three_mul_ofReal_div_three ε hε0
        simp only [zero_ne_one, ↓reduceIte]
        rw [h0, h1, ← ENNReal.ofReal_add (sub_nonneg.mpr hε1) hε0, sub_add_cancel,
          ENNReal.ofReal_one]
      · simp only [hb, ↓reduceIte, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue]
        have h0 : (∑ _s : ZMod 3, ENNReal.ofReal (1 / 3)) = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]
          rw [three_mul_ofReal_div_three 1 (by norm_num), ENNReal.ofReal_one]
        simp only [↓reduceIte, one_ne_zero, Finset.sum_const_zero, add_zero]
        exact h0)

private lemma biasedKeyPMF_apply (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (b : ZMod 3) (k : Fin 2 × ZMod 3) :
    biasedKeyPMF ε hε0 hε1 b k =
      if b = 1 then
        if k.1 = 1 then ENNReal.ofReal (ε / 3) else ENNReal.ofReal ((1 - ε) / 3)
      else
        if k.1 = 0 then ENNReal.ofReal (1 / 3) else 0 := rfl

/-- Two-server additive key pair expanding server `0`'s key `k` with server `1`'s share
`(0, b - k.2)` so that the evaluation outputs sum to `b`. -/
def biasedPair (b : ZMod 3) (k : Fin 2 × ZMod 3) : Fin 2 → Fin 2 × ZMod 3
  | 0 => k
  | 1 => (0, b - k.2)

/-- Explicit `2`-server, `1`-bit itDPF scheme over `ZMod 3` whose server-`0` marginal leaks
`f 0 = 1` versus `f 0 ≠ 1` with statistical distance `ε lam`. -/
noncomputable def biasedTwoServerDPF (ε : ℕ → ℝ) (hε0 : ∀ lam, 0 ≤ ε lam)
    (hε1 : ∀ lam, ε lam ≤ 1) : ItDPFScheme 2 1 (ZMod 3) (Fin 2 × ZMod 3) where
  gen lam f := (biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) (f 0)).map (biasedPair (f 0))
  eval _ k _ := k.2
  keyBitLen _ := 3

@[simp]
theorem biasedTwoServerDPF_gen (ε : ℕ → ℝ) (hε0 : ∀ lam, 0 ≤ ε lam) (hε1 : ∀ lam, ε lam ≤ 1)
    (lam : ℕ) (f : Fin 1 → ZMod 3) :
    (biasedTwoServerDPF ε hε0 hε1).gen lam f =
      (biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) (f 0)).map (biasedPair (f 0)) := rfl

@[simp]
theorem biasedTwoServerDPF_eval (ε : ℕ → ℝ) (hε0 : ∀ lam, 0 ≤ ε lam) (hε1 : ∀ lam, ε lam ≤ 1)
    (j : Fin 2) (k : Fin 2 × ZMod 3) (i : Fin 1) :
    (biasedTwoServerDPF ε hε0 hε1).eval j k i = k.2 := rfl

/-- `biasedTwoServerDPF` is correct for every choice of bias schedule `ε`. -/
theorem biasedTwoServerDPF_isCorrect (ε : ℕ → ℝ) (hε0 : ∀ lam, 0 ≤ ε lam)
    (hε1 : ∀ lam, ε lam ≤ 1) :
    (biasedTwoServerDPF ε hε0 hε1).IsCorrect := by
  intro lam α β k hk i
  simp only [biasedTwoServerDPF_gen, PMF.mem_support_map_iff] at hk
  obtain ⟨r, _, rfl⟩ := hk
  have hα : α = 0 := Fin.eq_zero α
  have hi : i = 0 := Fin.eq_zero i
  subst hα hi
  simp [Fin.sum_univ_two, biasedPair, pointFunction_self]

private lemma biasedTwoServerDPF_marginal_zero (ε : ℕ → ℝ) (hε0 : ∀ lam, 0 ≤ ε lam)
    (hε1 : ∀ lam, ε lam ≤ 1) (lam : ℕ) (b : ZMod 3) (q0 : ({(0 : Fin 2)} : Finset (Fin 2)) →
      Fin 2 × ZMod 3) :
    ((biasedTwoServerDPF ε hε0 hε1).genMarginal {0} lam (fun _ ↦ b)) q0 =
      biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) b (q0 ⟨0, Finset.mem_singleton_self 0⟩) := by
  let k₀ : Fin 2 × ZMod 3 := q0 ⟨0, Finset.mem_singleton_self 0⟩
  simp only [ItDPFScheme.genMarginal_def, biasedTwoServerDPF_gen, PMF.map_comp, PMF.map_apply,
    Function.comp_apply]
  rw [tsum_fintype, Finset.sum_eq_single k₀]
  · have hfun : q0 = (fun j : ({(0 : Fin 2)} : Finset (Fin 2)) ↦ biasedPair b k₀ j.1) := by
      ext j
      · have hj : j = ⟨0, Finset.mem_singleton_self 0⟩ :=
          Subtype.ext (Finset.mem_singleton.mp j.2)
        subst hj; rfl
      · have hj : j = ⟨0, Finset.mem_singleton_self 0⟩ :=
          Subtype.ext (Finset.mem_singleton.mp j.2)
        subst hj; rfl
    simp [hfun, biasedPair]
  · intro r _ hr
    have hne : q0 ≠ (fun j : ({(0 : Fin 2)} : Finset (Fin 2)) ↦ biasedPair b r j.1) := by
      intro heq
      have h0 := congrFun heq ⟨0, Finset.mem_singleton_self 0⟩
      exact hr h0.symm
    simp [hne]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ k₀))

private lemma biasedTwoServerDPF_marginal_one (ε : ℕ → ℝ) (hε0 : ∀ lam, 0 ≤ ε lam)
    (hε1 : ∀ lam, ε lam ≤ 1) (lam : ℕ) (b : ZMod 3) (q1 : ({(1 : Fin 2)} : Finset (Fin 2)) →
      Fin 2 × ZMod 3) :
    ((biasedTwoServerDPF ε hε0 hε1).genMarginal {1} lam (fun _ ↦ b)) q1 =
      if (q1 ⟨1, Finset.mem_singleton_self 1⟩).1 = 0 then ENNReal.ofReal (1 / 3) else 0 := by
  let k₁ : Fin 2 × ZMod 3 := q1 ⟨1, Finset.mem_singleton_self 1⟩
  classical
  have hcond : ∀ t : Fin 2, ∀ s : ZMod 3,
      (q1 = fun j : ({(1 : Fin 2)} : Finset (Fin 2)) ↦ biasedPair b (t, s) j.1) ↔
        (k₁.1 = 0 ∧ s = b - k₁.2) := by
    intro t s
    constructor
    · intro heq
      have h1 := congrFun heq ⟨1, Finset.mem_singleton_self 1⟩
      dsimp only [biasedPair] at h1
      have ht : k₁.1 = 0 := congrArg Prod.fst h1
      have hs : k₁.2 = b - s := congrArg Prod.snd h1
      exact ⟨ht, by rw [hs]; ring⟩
    · rintro ⟨ht, rfl⟩
      funext j
      have hj : j = ⟨1, Finset.mem_singleton_self 1⟩ :=
        Subtype.ext (Finset.mem_singleton.mp j.2)
      subst hj
      refine Prod.ext ?_ ?_
      · dsimp [biasedPair]
        exact ht
      · dsimp [biasedPair]
        ring
  simp only [ItDPFScheme.genMarginal_def, biasedTwoServerDPF_gen, PMF.map_comp, PMF.map_apply]
  rw [tsum_fintype, Fintype.sum_prod_type]
  by_cases hk1 : k₁.1 = 0
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk1))]
    calc (∑ t : Fin 2, ∑ s : ZMod 3, _)
        = ∑ t : Fin 2, biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) b (t, b - k₁.2) := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.sum_eq_single (b - k₁.2)]
          · have htrue : q1 = ((fun k (j : ({(1 : Fin 2)} : Finset (Fin 2))) ↦ k j.1) ∘
                biasedPair b) (t, b - k₁.2) := (hcond t (b - k₁.2)).mpr ⟨hk1, rfl⟩
            split_ifs
            rfl
          · intro s _ hs
            have hfalse : ¬ (q1 = ((fun k (j : ({(1 : Fin 2)} : Finset (Fin 2))) ↦ k j.1) ∘
                biasedPair b) (t, s)) := fun h ↦ hs ((hcond t s).mp h).2
            split_ifs
            rfl
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
      _ = ENNReal.ofReal (1 / 3) := by
          rw [Fin.sum_univ_two]
          by_cases hb : b = 1
          · simp only [biasedKeyPMF_apply, hb, ↓reduceIte, zero_ne_one]
            have hpos0 : 0 ≤ (1 - ε lam) / 3 :=
              div_nonneg (sub_nonneg.mpr (hε1 lam)) (by norm_num)
            rw [← ENNReal.ofReal_add hpos0 (div_nonneg (hε0 lam) (by norm_num))]
            congr 1
            ring
          · simp only [biasedKeyPMF_apply, hb, ↓reduceIte, one_ne_zero, add_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk1 h))]
    simp only [Function.comp_apply]
    refine Finset.sum_eq_zero fun t _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    have hfalse : ¬ (q1 = fun j : ({(1 : Fin 2)} : Finset (Fin 2)) ↦
        biasedPair b (t, s) j.1) := fun h ↦ hk1 ((hcond t s).mp h).1
    simp [hfalse]

/-- Quantitative statistical `1`-privacy of `biasedTwoServerDPF ε`: the statistical distance
between any two `1`-server marginals is at most `ε lam`. -/
theorem biasedTwoServerDPF_isStatisticallyPrivateWith (ε : ℕ → ℝ) (hε0 : ∀ lam, 0 ≤ ε lam)
    (hε1 : ∀ lam, ε lam ≤ 1) :
    (biasedTwoServerDPF ε hε0 hε1).IsStatisticallyPrivateWith 1 ε := by
  classical
  intro lam α₀ α₁ β₀ β₁ T hT
  have hα₀ : α₀ = 0 := Fin.eq_zero α₀
  have hα₁ : α₁ = 0 := Fin.eq_zero α₁
  subst hα₀ hα₁
  have hpf : ∀ b : ZMod 3, pointFunction 1 0 b = fun _ ↦ b := by
    intro b
    ext i
    simp [Fin.eq_zero i, pointFunction_self]
  rw [hpf β₀, hpf β₁]
  by_cases hT0 : T = ∅
  · subst hT0
    have heq : (biasedTwoServerDPF ε hε0 hε1).genMarginal ∅ lam (fun _ ↦ β₀) =
        (biasedTwoServerDPF ε hε0 hε1).genMarginal ∅ lam (fun _ ↦ β₁) := by
      ext q
      have huniq : ∀ P : PMF ((∅ : Finset (Fin 2)) → Fin 2 × ZMod 3), P q = 1 := by
        intro P
        have hsum := P.tsum_coe
        rw [tsum_fintype] at hsum
        have huniv : (Finset.univ : Finset ((∅ : Finset (Fin 2)) → Fin 2 × ZMod 3)) = {q} := by
          ext r
          simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          exact Subsingleton.elim r q
        rw [huniv, Finset.sum_singleton] at hsum
        exact hsum
      rw [huniq, huniq]
    rw [heq, Computability.statisticalDistance_self]
    exact hε0 lam
  · have hcard1 : T.card = 1 := by
      have hpos : 0 < T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hT0)
      omega
    obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hcard1
    fin_cases j
    · change Computability.statisticalDistance
          ((biasedTwoServerDPF ε hε0 hε1).genMarginal {0} lam (fun _ ↦ β₀))
          ((biasedTwoServerDPF ε hε0 hε1).genMarginal {0} lam (fun _ ↦ β₁)) ≤ ε lam
      rw [Computability.statisticalDistance_def]
      let e : (({(0 : Fin 2)} : Finset (Fin 2)) → Fin 2 × ZMod 3) ≃ Fin 2 × ZMod 3 :=
        { toFun := fun q ↦ q ⟨0, Finset.mem_singleton_self 0⟩
          invFun := fun k _ ↦ k
          left_inv := fun q ↦ by
            ext ⟨a, ha⟩
            · have ha0 : a = 0 := Finset.mem_singleton.mp ha
              subst ha0; rfl
            · have ha0 : a = 0 := Finset.mem_singleton.mp ha
              subst ha0; rfl
          right_inv := fun _ ↦ rfl }
      have hsum : ∑ q : ({(0 : Fin 2)} : Finset (Fin 2)) → Fin 2 × ZMod 3,
          |(((biasedTwoServerDPF ε hε0 hε1).genMarginal {0} lam (fun _ ↦ β₀)) q).toReal -
            (((biasedTwoServerDPF ε hε0 hε1).genMarginal {0} lam (fun _ ↦ β₁)) q).toReal| =
          ∑ k : Fin 2 × ZMod 3,
            |(biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₀ k).toReal -
              (biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₁ k).toReal| := by
        rw [← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [biasedTwoServerDPF_marginal_zero, biasedTwoServerDPF_marginal_zero]
        rfl
      rw [hsum, Fintype.sum_prod_type, Fin.sum_univ_two]
      have hpos_eps : 0 ≤ ε lam := hε0 lam
      have hle_eps : ε lam ≤ 1 := hε1 lam
      have hterm0 : ∀ s : ZMod 3,
          |(biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₀ (0, s)).toReal -
            (biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₁ (0, s)).toReal| ≤ ε lam / 3 := by
        intro s
        have hpos_div : 0 ≤ (1 - ε lam) / 3 := div_nonneg (sub_nonneg.mpr hle_eps) (by norm_num)
        have hpos_eps3 : 0 ≤ ε lam / 3 := div_nonneg hpos_eps (by norm_num)
        simp only [biasedKeyPMF_apply, zero_ne_one, ↓reduceIte]
        by_cases h0 : β₀ = 1 <;> by_cases h1 : β₁ = 1
        · simp only [h0, h1, ↓reduceIte, sub_self, abs_zero]
          exact hpos_eps3
        · simp only [h0, h1, ↓reduceIte]
          rw [ENNReal.toReal_ofReal hpos_div, ENNReal.toReal_ofReal (by norm_num)]
          rw [show ((1 - ε lam) / 3 - 1 / 3 : ℝ) = -(ε lam / 3) by ring, abs_neg,
            abs_of_nonneg hpos_eps3]
        · simp only [h0, h1, ↓reduceIte]
          rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hpos_div]
          rw [show (1 / 3 - (1 - ε lam) / 3 : ℝ) = ε lam / 3 by ring,
            abs_of_nonneg hpos_eps3]
        · simp only [h0, h1, ↓reduceIte, sub_self, abs_zero]
          exact hpos_eps3
      have hterm1 : ∀ s : ZMod 3,
          |(biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₀ (1, s)).toReal -
            (biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₁ (1, s)).toReal| ≤ ε lam / 3 := by
        intro s
        have hpos_eps3 : 0 ≤ ε lam / 3 := div_nonneg hpos_eps (by norm_num)
        simp only [biasedKeyPMF_apply, one_ne_zero, ↓reduceIte]
        by_cases h0 : β₀ = 1 <;> by_cases h1 : β₁ = 1
        · simp only [h0, h1, ↓reduceIte, sub_self, abs_zero]
          exact hpos_eps3
        · simp only [h0, h1, ↓reduceIte, ENNReal.toReal_zero, sub_zero]
          rw [ENNReal.toReal_ofReal hpos_eps3, abs_of_nonneg hpos_eps3]
        · simp only [h0, h1, ↓reduceIte, ENNReal.toReal_zero, zero_sub, abs_neg]
          rw [ENNReal.toReal_ofReal hpos_eps3, abs_of_nonneg hpos_eps3]
        · simp only [h0, h1, ↓reduceIte, sub_self, abs_zero]
          exact hpos_eps3
      have hs0 : (∑ s : ZMod 3,
          |(biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₀ (0, s)).toReal -
            (biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₁ (0, s)).toReal|) ≤ ε lam := by
        calc ∑ s : ZMod 3, _ ≤ ∑ _s : ZMod 3, (ε lam / 3) :=
              Finset.sum_le_sum fun s _ ↦ hterm0 s
          _ = ε lam := by simp [ZMod.card]; ring
      have hs1 : (∑ s : ZMod 3,
          |(biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₀ (1, s)).toReal -
            (biasedKeyPMF (ε lam) (hε0 lam) (hε1 lam) β₁ (1, s)).toReal|) ≤ ε lam := by
        calc ∑ s : ZMod 3, _ ≤ ∑ _s : ZMod 3, (ε lam / 3) :=
              Finset.sum_le_sum fun s _ ↦ hterm1 s
          _ = ε lam := by simp [ZMod.card]; ring
      linarith
    · change Computability.statisticalDistance
          ((biasedTwoServerDPF ε hε0 hε1).genMarginal {1} lam (fun _ ↦ β₀))
          ((biasedTwoServerDPF ε hε0 hε1).genMarginal {1} lam (fun _ ↦ β₁)) ≤ ε lam
      have heq : (biasedTwoServerDPF ε hε0 hε1).genMarginal {1} lam (fun _ ↦ β₀) =
          (biasedTwoServerDPF ε hε0 hε1).genMarginal {1} lam (fun _ ↦ β₁) := by
        ext q
        rw [biasedTwoServerDPF_marginal_one, biasedTwoServerDPF_marginal_one]
      rw [heq, Computability.statisticalDistance_self]
      exact hε0 lam

/-- When `ε lam = (1 / 3) * (1 / 2) ^ lam`, `biasedTwoServerDPF ε` is genuinely
statistically `1`-private (`IsStatisticallyPrivate 1`). -/
theorem biasedTwoServerDPF_isStatisticallyPrivate :
    let ε : ℕ → ℝ := fun lam ↦ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ lam
    have hε0 : ∀ lam, 0 ≤ ε lam := fun lam ↦ by positivity
    have hε1 : ∀ lam, ε lam ≤ 1 := fun lam ↦ by
      have hp : (1 / 2 : ℝ) ^ lam ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      change (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ lam ≤ 1
      linarith
    (biasedTwoServerDPF ε hε0 hε1).IsStatisticallyPrivate 1 := by
  intro ε hε0 hε1
  refine ⟨ε, ⟨hε0, fun c ↦ ?_⟩, biasedTwoServerDPF_isStatisticallyPrivateWith ε hε0 hε1⟩
  have hlo : (fun lam : ℕ ↦ (lam : ℝ) ^ c * (1 / 2 : ℝ) ^ lam) =o[Filter.atTop]
      (fun lam : ℕ ↦ (1 : ℝ) ^ lam) :=
    isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt c (by norm_num)
  have hbig : (fun lam : ℕ ↦ ε lam * (lam : ℝ) ^ c) =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    have h1 := hlo.isBigO.const_mul_left (1 / 3 : ℝ)
    refine h1.congr' ?_ ?_
    · filter_upwards with lam
      dsimp only [ε]
      ring
    · filter_upwards with lam
      simp
  exact hbig

/-- **Counterexample to dropping statistical-distance slack in `\label{thm:verifiable}`**:
for any `0 < ε` with `ε ≤ 1 / 3`, the `2`-server `ringEDPIR` scheme over `ZMod 3`
(`|R*|⁻¹ = 1 / 2`) instantiated with `biasedTwoServerDPF (fun _ ↦ ε)` is correct and
statistically `1`-private with distance `ε` (and when `ε(λ) = (1 / 3) * (1 / 2) ^ λ`,
statistically `1`-private), yet fails `(1, 1 / 2)`-verifiability: on database `x = 0`, index
`α = 0`, coalition `V = {0}`, and the deterministic adversary returning `1` when `q_0.1 = 1`
and `2` otherwise, `verExperiment` succeeds with probability `1 / 2 + ε / 2 > 1 / 2`. -/
theorem statisticalPrivacy_verifiability_slack_counterexample (ε : ℝ) (hε_pos : 0 < ε)
    (hε_le : ε ≤ 1 / 3) :
    have hε0 : ∀ _ : ℕ, 0 ≤ ε := fun _ ↦ le_of_lt hε_pos
    have hε1 : ∀ _ : ℕ, ε ≤ 1 := fun _ ↦ by linarith
    let dpf : ItDPFScheme 2 1 (ZMod (3 ^ 1)) (Fin 2 × ZMod 3) :=
      biasedTwoServerDPF (fun _ ↦ ε) hε0 hε1
    let pir := ringEDPIR (p := 3) (τ := 1) dpf
    pir.IsCorrect ∧
    pir.IsStatisticallyPrivateWith 1 (fun _ ↦ ε) ∧
    ¬ pir.IsVerifiable 1 (1 / 2 : ℝ) := by
  intro hε0 hε1 dpf pir
  have hcorr : dpf.IsCorrect := biasedTwoServerDPF_isCorrect (fun _ ↦ ε) hε0 hε1
  have hpriv : dpf.IsStatisticallyPrivateWith 1 (fun _ ↦ ε) :=
    biasedTwoServerDPF_isStatisticallyPrivateWith (fun _ ↦ ε) hε0 hε1
  refine ⟨ringEDPIR_isCorrect (p := 3) (τ := 1) (by omega) hcorr,
    ringEDPIR_isStatisticallyPrivateWith (p := 3) (τ := 1) hpriv, ?_⟩
  intro hver
  let x : Fin 1 → Bool := fun _ ↦ false
  let α : Fin 1 := 0
  let V : Finset (Fin 2) := {0}
  let adv : (V → Fin 2 × ZMod 3) → PMF (V → ZMod 3) := fun qV ↦
    PMF.pure (fun _ ↦ if (qV ⟨0, Finset.mem_singleton_self 0⟩).1 = 1 then 1 else 2)
  have hV : V.card ≤ 1 := by simp [V]
  have hle := hver 0 x α V adv hV
  have hprob : ((pir.verExperiment 0 x α V adv) true).toReal = 1 / 2 + ε / 2 := by
    have hhonest : ∀ q j, pir.ans x q j = 0 := by
      intro q j
      simp [pir, ringEDPIR_ans, x]
    have hreconstruct : ∀ (β : (ZMod (3 ^ 1))ˣ) (a0 : ZMod 3),
        (pir.reconstruct (fun j : Fin 2 ↦ if hj : j ∈ V then a0 else 0) β ≠ some false ∧
          pir.reconstruct (fun j : Fin 2 ↦ if hj : j ∈ V then a0 else 0) β ≠ none) ↔
          a0 = (β : ZMod 3) := by
      intro β a0
      have hsum : (∑ j : Fin 2, if hj : j ∈ V then a0 else (0 : ZMod 3)) = a0 := by
        simp [V]
      simp only [pir, ringEDPIR_reconstruct, hsum]
      constructor
      · intro ⟨hne_false, hne_none⟩
        split_ifs at hne_false hne_none with h0 h1
        · exact absurd rfl hne_false
        · calc a0 = (β : ZMod 3) * (((β⁻¹ : (ZMod 3)ˣ) : ZMod 3) * a0) := by
                rw [← mul_assoc, Units.mul_inv, one_mul]
            _ = (β : ZMod 3) * 1 := by rw [h1]
            _ = (β : ZMod 3) := mul_one _
        · exact absurd rfl hne_none
      · rintro rfl
        have hu : ((β⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (β : ZMod 3) = 1 := Units.inv_mul β
        simp [hu]
    have hver_eq : (pir.verExperiment 0 x α V adv) true =
        ((PMF.uniformFintype (ZMod 3)ˣ).bind fun β ↦
          (biasedKeyPMF ε (hε0 0) (hε1 0) (β : ZMod 3)).bind fun r ↦
            PMF.pure (decide ((if r.1 = 1 then (1 : ZMod 3) else 2) = (β : ZMod 3)))) true := by
      simp only [pir, ItEDPIRScheme.verExperiment_def, ringEDPIR_que, dpf, biasedTwoServerDPF_gen,
        PMF.bind_bind, PMF.pure_bind]
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun β ↦ ?_
      congr 1
      have hpf : pointFunction 1 α (β : ZMod 3) 0 = (β : ZMod 3) := by
        simp [α, pointFunction_self]
      rw [hpf, PMF.bind_map]
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun r ↦ ?_
      congr 1
      simp only [Function.comp_apply, adv, PMF.pure_bind]
      have hif : (fun j : Fin 2 ↦ if hj : j ∈ V then
          (if (biasedPair (β : ZMod 3) r 0).1 = 1 then (1 : ZMod 3) else 2)
          else (ringEDPIR dpf).ans x (biasedPair (β : ZMod 3) r j) j) =
          fun j : Fin 2 ↦ if hj : j ∈ V then
            (if r.1 = 1 then (1 : ZMod 3) else 2) else 0 := by
        ext j
        by_cases hj : j ∈ V
        · simp only [hj, ↓reduceDIte]
          rfl
        · simp only [hj, ↓reduceDIte]
          exact hhonest (biasedPair (β : ZMod 3) r j) j
      have hiff := hreconstruct β (if r.1 = 1 then (1 : ZMod 3) else 2)
      have hdec_eq : decide ((ringEDPIR dpf).reconstruct
            (fun j : Fin 2 ↦ if hj : j ∈ V then
              (if (biasedPair (β : ZMod 3) r 0).1 = 1 then (1 : ZMod 3) else 2)
              else (ringEDPIR dpf).ans x (biasedPair (β : ZMod 3) r j) j) β ≠ some (x α) ∧
            (ringEDPIR dpf).reconstruct
            (fun j : Fin 2 ↦ if hj : j ∈ V then
              (if (biasedPair (β : ZMod 3) r 0).1 = 1 then (1 : ZMod 3) else 2)
              else (ringEDPIR dpf).ans x (biasedPair (β : ZMod 3) r j) j) β ≠ none) =
          decide ((if r.1 = 1 then (1 : ZMod 3) else 2) = (β : ZMod 3)) := by
        have hfalse : x α = false := rfl
        rw [hif, hfalse]
        exact decide_eq_decide.mpr hiff
      rw [hdec_eq]
    rw [hver_eq]
    have hcard_u : Fintype.card (ZMod 3)ˣ = 2 := by
      simpa using card_units_zmod_prime_pow 3 1 (le_refl 1)
    have hinner1 : ((biasedKeyPMF ε (hε0 0) (hε1 0) (1 : ZMod 3)).bind fun r ↦
        PMF.pure (decide ((if r.1 = 1 then (1 : ZMod 3) else 2) = 1))) true =
        ENNReal.ofReal ε := by
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0 : (∑ s : ZMod 3, biasedKeyPMF ε (hε0 0) (hε1 0) 1 (0, s) *
          PMF.pure (decide ((if (0 : Fin 2) = 1 then (1 : ZMod 3) else 2) = 1)) true) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        have hne : (2 : ZMod 3) ≠ 1 := by decide
        simp [hne]
      have h1 : (∑ _s : ZMod 3, biasedKeyPMF ε (hε0 0) (hε1 0) 1 (1, _s) *
          PMF.pure (decide ((if (1 : Fin 2) = 1 then (1 : ZMod 3) else 2) = 1)) true) =
          ENNReal.ofReal ε := by
        simp only [↓reduceIte, decide_true, PMF.pure_apply, mul_one, biasedKeyPMF_apply]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
        exact three_mul_ofReal_div_three ε (hε0 0)
      rw [h0, h1, zero_add]
    have hinner2 : ((biasedKeyPMF ε (hε0 0) (hε1 0) (2 : ZMod 3)).bind fun r ↦
        PMF.pure (decide ((if r.1 = 1 then (1 : ZMod 3) else 2) = 2))) true = 1 := by
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h2ne1 : (2 : ZMod 3) ≠ 1 := by decide
      have h1ne2 : (1 : ZMod 3) ≠ 2 := by decide
      have h0 : (∑ _s : ZMod 3, biasedKeyPMF ε (hε0 0) (hε1 0) 2 (0, _s) *
          PMF.pure (decide ((if (0 : Fin 2) = 1 then (1 : ZMod 3) else 2) = 2)) true) = 1 := by
        simp only [zero_ne_one, ↓reduceIte, decide_true, PMF.pure_apply, mul_one,
          biasedKeyPMF_apply, h2ne1]
        simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_ofNat]
        rw [three_mul_ofReal_div_three 1 (by norm_num), ENNReal.ofReal_one]
      have h1 : (∑ s : ZMod 3, biasedKeyPMF ε (hε0 0) (hε1 0) 2 (1, s) *
          PMF.pure (decide ((if (1 : Fin 2) = 1 then (1 : ZMod 3) else 2) = 2)) true) = 0 := by
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        simp [h1ne2]
      rw [h0, h1, add_zero]
    let u1 : (ZMod 3)ˣ := 1
    let u2 : (ZMod 3)ˣ := -1
    have hu12 : u1 ≠ u2 := by decide
    have hu_univ : (Finset.univ : Finset (ZMod 3)ˣ) = {u1, u2} := by
      ext β
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hval : (β : ZMod 3) = 1 ∨ (β : ZMod 3) = 2 := by
        have h0 : (β : ZMod 3) ≠ 0 := β.ne_zero
        have hcases : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
        rcases hcases (β : ZMod 3) with h | h | h
        · exact absurd h h0
        · left; exact h
        · right; exact h
      rcases hval with h | h
      · left; exact Units.ext h
      · right; exact Units.ext (by
          have h2 : (u2 : ZMod 3) = 2 := by decide
          rw [h, h2])
    rw [PMF.bind_apply, tsum_fintype, hu_univ, Finset.sum_pair hu12]
    have hu1_val : (u1 : ZMod 3) = 1 := rfl
    have hu2_val : (u2 : ZMod 3) = 2 := by decide
    rw [PMF.uniformFintype_apply, PMF.uniformFintype_apply, hcard_u, hu1_val, hu2_val, hinner1,
      hinner2]
    simp only [Nat.cast_ofNat, mul_one]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (by simp)) (by simp)]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (hε0 0)]
    norm_num
    ring
  linarith

/-- **Counterexample to single-solution claim in Lemma 2 proof**:
over `ZMod (2 ^ 2)` (`p = 2, τ = 2, m = 2`), for `x₀ = (false, false)` (`0`),
`y = (false, true)` (`2`), and nonzero offset `Δ = 2 ≠ 0`, the equation
`Δ = β * (bitsToZMod 2 2 y - bitsToZMod 2 2 x₀)` has `2 > 1` solutions `β ∈ (ZMod (2 ^ 2))ˣ`
(namely `β = 1` and `β = 3`), refuting the intermediate step in Lemma 2's proof asserting at most
`1` solution per candidate `x̂_α ≠ x_α`. -/
theorem zmod4_unit_linear_two_solutions :
    let x₀ : Fin 2 → Bool := fun _ ↦ false
    let y : Fin 2 → Bool := ![false, true]
    let Δ : ZMod (2 ^ 2) := 2
    Δ ≠ 0 ∧
    (Finset.univ.filter fun β : (ZMod (2 ^ 2))ˣ ↦
      Δ = (β : ZMod (2 ^ 2)) * (bitsToZMod 2 2 y - bitsToZMod 2 2 x₀)).card = 2 := by
  decide

/-- **Counterexample to unrestricted `m`-bit correctness in Theorem 5**:
when `p = 2, τ = 1, m = 2` (`2 ^ m = 4 > 2 = p ^ τ`), the `2`-server additive-sharing itDPF over
`ZMod (2 ^ 1)` is correct, yet `mBitRingEDPIR 2 dpf` is not `IsCorrect` because `2`-bit entries
cannot inject into `ZMod 2`. -/
theorem mBitRingEDPIR_not_isCorrect_of_gt :
    let dpf := additiveSharingDPF 2 1 (ZMod (2 ^ 1)) (by omega)
    dpf.IsCorrect ∧ ¬ (mBitRingEDPIR (p := 2) (τ := 1) 2 dpf).IsCorrect := by
  intro dpf
  refine ⟨additiveSharingDPF_isCorrect 2 1 (ZMod (2 ^ 1)) (by omega), fun hcorr ↦ ?_⟩
  let x : Fin 1 → (Fin 2 → Bool) := fun _ _ ↦ true
  let r : Fin 1 → (Fin 1 → ZMod (2 ^ 1)) := fun _ _ ↦ 0
  let β : (ZMod (2 ^ 1))ˣ := 1
  have hmem : (expandAdditiveShare (pointFunction 1 0 (β : ZMod (2 ^ 1))) r, β) ∈
      ((mBitRingEDPIR (p := 2) (τ := 1) 2 dpf).que 0 0).support := by
    rw [mBitRingEDPIR_que, PMF.mem_support_bind_iff]
    refine ⟨β, by simp [PMF.support_uniformFintype], ?_⟩
    rw [PMF.mem_support_bind_iff]
    refine ⟨expandAdditiveShare (pointFunction 1 0 (β : ZMod (2 ^ 1))) r, ?_, by simp⟩
    rw [additiveSharingDPF_gen, PMF.mem_support_map_iff]
    exact ⟨r, by simp [PMF.support_uniformFintype], rfl⟩
  have heq := hcorr 0 x 0 _ hmem
  simp only [mBitRingEDPIR_reconstruct, zmodToBits_def] at heq
  split_ifs at heq with hlt
  simp only [Option.some.injEq] at heq
  have hbit1 := congrFun heq 1
  simp only [Fin.val_one, x] at hbit1
  have hlt2 : (((β⁻¹ : (ZMod (2 ^ 1))ˣ) : ZMod (2 ^ 1)) *
      ∑ j : Fin 2, (mBitRingEDPIR (p := 2) (τ := 1) 2 dpf).ans x
        (expandAdditiveShare (pointFunction 1 0 (β : ZMod (2 ^ 1))) r j) j).val < 2 ^ 1 :=
    ZMod.val_lt _
  rw [Nat.testBit_lt_two_pow hlt2] at hbit1
  exact Bool.false_ne_true hbit1

end Counterexample

end Papers.arxiv_2604_00411
