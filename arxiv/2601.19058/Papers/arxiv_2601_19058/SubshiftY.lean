module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arantha Ranu, "Failure of the Gibbs
   inequality for continuous potentials", arXiv:2601.19058, https://arxiv.org/abs/2601.19058.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Papers.arxiv_2601_19058.OdometerSetA
import Papers.arxiv_2601_19058.OdometerEntropy

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# The Coding Map $\Phi$, Subshift $(Y, \sigma)$, and Word Complexity Bound

This module formalizes Section 2 (`\label{prelim}`), Section 3 (`\label{const}`), Section 4
(`\label{mu}`), and Lemma `\label{exist1}` of Arantha Ranu, *Failure of the Gibbs inequality for
continuous potentials* (`arXiv:2601.19058`):

1. **Two-sided full shift $(Z, \sigma)$ and symmetric ultrametric**: `FullShiftSpace := ℤ → Bool`
   (`false` = $\alpha$, `true` = $\beta$),
   `fullShiftMap := SymbolicDynamics.FullShift.shift (1 : ℤ)`,
   one-sided and symmetric cylinders `wordCyl` / `symmCyl`, the all-$\beta$ fixed point `allBeta`
   ($o$), and the symmetric ultrametric `distZ` ($d_Z(z, z') = 2^{-\min\{|i| : z_i \ne z'_i\}}$)
   inducing the product topology on `FullShiftSpace`.
2. **Coding map $\Phi : X \to Z$ and subshift $Y = \overline{\Phi(X)}$**: `codingBit` ($\phi$),
   `codingMap` ($\Phi(x)_n = \phi(T^n(x))$), semiconjugacy $\sigma \circ \Phi = \Phi \circ T$
   (`\label{blah}`), `subshiftY : SymbolicDynamics.FullShift.Subshift Bool ℤ`, $o \in Y$, and the
   pushforward measure `pushforwardMeasure := odometerMeasure.map codingMap` ($\mu = \Phi_* \nu$)
   with $\mu(Y) = 1$, $h_\mu(\sigma) = 0$, and $\frac{5}{32} \le \mu([\beta]_Z) \le \frac{6}{32}$
   (Lemma `\label{calc}`).
3. **Structure of $Y$ and polynomial word complexity**:
   - Lemma `\label{4.1}` (`exists_shift_mem_cyl_alpha_beta_pow`),
   - Lemma `\label{4.2}` (`mem_range_codingMap_of_no_beta_tails`),
   - Theorem `\label{Y}` (`mem_subshiftY_trichotomy`),
   - Lemma `\label{exist1}` (`card_subshiftLanguage_le`: $|\mathcal{L}_d(Y)| \le 2(d+1)^3$).

## Main declarations

- `Papers.arxiv_2601_19058.FullShiftSpace`, `Papers.arxiv_2601_19058.fullShiftMap`,
  `Papers.arxiv_2601_19058.wordCyl`, `Papers.arxiv_2601_19058.allBeta`,
  `Papers.arxiv_2601_19058.distZ`, `Papers.arxiv_2601_19058.codingBit`,
  `Papers.arxiv_2601_19058.codingMap`, `Papers.arxiv_2601_19058.subshiftY`,
  `Papers.arxiv_2601_19058.subshiftLanguage`, `Papers.arxiv_2601_19058.pushforwardMeasure`.
- `Papers.arxiv_2601_19058.exists_shift_mem_cyl_alpha_beta_pow`,
  `Papers.arxiv_2601_19058.mem_range_codingMap_of_no_beta_tails`,
  `Papers.arxiv_2601_19058.mem_subshiftY_trichotomy`,
  `Papers.arxiv_2601_19058.card_subshiftLanguage_le`.

## Source correspondence

Corresponds to Section 2 (`\label{prelim}`), Section 3 (`\label{const}`,
Lemmas `\label{4.1}`–`\label{4.2}`, Theorem `\label{Y}`), Section 4 (`\label{mu}`),
and Lemma `\label{exist1}` of `main.tex`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set SymbolicDynamics.FullShift
open scoped ENNReal Topology

namespace Papers.arxiv_2601_19058

/-! ### 1. Full shift `(Z, σ)`, cylinders, and symmetric ultrametric `d_Z` -/

/-- The two-sided binary full shift configuration space $Z = \{\alpha, \beta\}^{\mathbb{Z}}$,
where `false` represents $\alpha$ and `true` represents $\beta$. -/
abbrev FullShiftSpace : Type := ℤ → Bool

/-- The unit left shift map $\sigma : Z \to Z$, $(\sigma(z))_k = z_{k+1}$. -/
def fullShiftMap : FullShiftSpace ≃ₜ FullShiftSpace where
  toFun := shift (1 : ℤ)
  invFun := shift (-1 : ℤ)
  left_inv z := by ext k; simp [shift_apply]
  right_inv z := by ext k; simp [shift_apply]
  continuous_toFun := continuous_shift (1 : ℤ)
  continuous_invFun := continuous_shift (-1 : ℤ)

@[simp, grind =]
theorem fullShiftMap_apply (z : FullShiftSpace) (k : ℤ) :
    fullShiftMap z k = z (k + 1) := by
  simp [fullShiftMap, shift_apply, add_comm]

@[simp, grind =]
theorem fullShiftMap_symm_apply (z : FullShiftSpace) (k : ℤ) :
    fullShiftMap.symm z k = z (k - 1) := by
  simp [fullShiftMap, shift_apply, sub_eq_add_neg, add_comm]

theorem fullShiftMap_iterate_apply (n : ℕ) (z : FullShiftSpace) (k : ℤ) :
    (fullShiftMap^[n]) z k = z (k + (n : ℤ)) := by
  induction n generalizing z k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, fullShiftMap_apply]
    exact congrArg z (by omega)

theorem fullShiftMap_symm_iterate_apply (n : ℕ) (z : FullShiftSpace) (k : ℤ) :
    (fullShiftMap.symm^[n]) z k = z (k - (n : ℤ)) := by
  induction n generalizing z k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, fullShiftMap_symm_apply]
    exact congrArg z (by omega)

/-- The all-$\beta$ fixed point $o = \overline{\beta} \in Z$. -/
def allBeta : FullShiftSpace := fun _ ↦ true

@[simp]
theorem allBeta_apply (k : ℤ) : allBeta k = true := rfl

@[simp]
theorem fullShiftMap_allBeta : fullShiftMap allBeta = allBeta := by
  ext k; simp [allBeta]

/-- The $n$-cylinder $[w_0 \dots w_{n-1}]_Z = \{z \in Z : \forall i < n, z_i = w_i\}$ for a finite
word $w : \mathrm{List}\ \mathrm{Bool}$. -/
def wordCyl (w : List Bool) : Set FullShiftSpace :=
  {z : FullShiftSpace | ∀ (i : ℕ) (hi : i < w.length), z (i : ℤ) = w[i]}

theorem wordCyl_def (w : List Bool) :
    wordCyl w = {z : FullShiftSpace | ∀ (i : ℕ) (hi : i < w.length), z (i : ℤ) = w[i]} := rfl

@[simp, grind =]
theorem mem_wordCyl_iff {w : List Bool} {z : FullShiftSpace} :
    z ∈ wordCyl w ↔ ∀ (i : ℕ) (hi : i < w.length), z (i : ℤ) = w[i] := Iff.rfl

theorem wordCyl_eq_cylinder (w : List Bool) :
    wordCyl w = cylinder ((Finset.range w.length).image Nat.cast)
      (fun k : ℤ ↦ if hk : 0 ≤ k ∧ k.toNat < w.length then w[k.toNat] else false) := by
  ext z
  simp only [mem_wordCyl_iff, SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_image,
    Finset.mem_range]
  refine ⟨fun h k hk ↦ ?_, fun h i hi ↦ ?_⟩
  · rcases hk with ⟨i, hi, rfl⟩
    simp [hi, h i hi]
  · have := h (i : ℤ) ⟨i, hi, rfl⟩
    simpa [hi] using this

theorem isClopen_wordCyl (w : List Bool) : IsClopen (wordCyl w) := by
  rw [wordCyl_eq_cylinder]
  exact ⟨isClosed_cylinder _ _, isOpen_cylinder _ _⟩

theorem measurableSet_wordCyl (w : List Bool) : MeasurableSet (wordCyl w) :=
  (isClopen_wordCyl w).1.measurableSet

/-- Symmetric cylinder $[z_{-m} \dots z_{-1}.z_0 \dots z_{m-1}]_Z$ of radius $m \in \mathbb{N}$
centered at $z \in Z$, specifying coordinates $|i| < m$. -/
def symmCyl (m : ℕ) (z : FullShiftSpace) : Set FullShiftSpace :=
  {z' : FullShiftSpace | ∀ i : ℤ, |i| < (m : ℤ) → z' i = z i}

@[simp, grind =]
theorem mem_symmCyl_iff {m : ℕ} {z z' : FullShiftSpace} :
    z' ∈ symmCyl m z ↔ ∀ i : ℤ, |i| < (m : ℤ) → z' i = z i := Iff.rfl

theorem isClopen_symmCyl (m : ℕ) (z : FullShiftSpace) : IsClopen (symmCyl m z) := by
  have heq : symmCyl m z = cylinder (Finset.Ioo (-(m : ℤ)) (m : ℤ)) z := by
    ext z'; simp only [mem_symmCyl_iff, SymbolicDynamics.FullShift.mem_cylinder, Finset.mem_Ioo,
      abs_lt]
  rw [heq]
  exact ⟨isClosed_cylinder _ _, isOpen_cylinder _ _⟩

/-- The symmetric ultrametric $d_Z(z, z') = 2^{-\min\{|i| : z_i \ne z'_i\}}$ on $Z$
(with $d_Z(z, z) = 0$). -/
noncomputable def distZ (z z' : FullShiftSpace) : ℝ := by
  classical
  exact if h : ∃ m : ℕ, ∃ i : ℤ, |i| = (m : ℤ) ∧ z i ≠ z' i then
    (2 : ℝ) ^ (-((Nat.find h : ℕ) : ℤ))
  else 0

theorem distZ_self (z : FullShiftSpace) : distZ z z = 0 := by
  classical simp [distZ]

theorem distZ_nonneg (z z' : FullShiftSpace) : 0 ≤ distZ z z' := by
  classical
  unfold distZ
  split_ifs
  · positivity
  · exact le_rfl

theorem distZ_symm (z z' : FullShiftSpace) : distZ z z' = distZ z' z := by
  classical
  have hex : (∃ m : ℕ, ∃ i : ℤ, |i| = (m : ℤ) ∧ z i ≠ z' i) ↔
      (∃ m : ℕ, ∃ i : ℤ, |i| = (m : ℤ) ∧ z' i ≠ z i) := by
    simp only [ne_comm]
  simp only [distZ]
  split_ifs with h1 h2 h2
  · have hfind_eq : Nat.find h1 = Nat.find h2 := by
      refine le_antisymm (Nat.find_le ?_) (Nat.find_le ?_)
      · obtain ⟨i, hi, hne⟩ := Nat.find_spec h2
        exact ⟨i, hi, hne.symm⟩
      · obtain ⟨i, hi, hne⟩ := Nat.find_spec h1
        exact ⟨i, hi, hne.symm⟩
    rw [hfind_eq]
  · exact False.elim (h2 (hex.mp h1))
  · exact False.elim (h1 (hex.mpr h2))
  · rfl

theorem distZ_le_two_pow_neg_iff {z z' : FullShiftSpace} {n : ℕ} :
    distZ z z' ≤ (2 : ℝ) ^ (-(n : ℤ)) ↔ ∀ i : ℤ, |i| < (n : ℤ) → z i = z' i := by
  classical
  simp only [distZ]
  split_ifs with h
  · rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff, Nat.cast_le]
    constructor
    · intro hle i hi
      by_contra hne
      have hmin := Nat.find_min' h ⟨i, (Int.natCast_natAbs i).symm, hne⟩
      have hi_abs : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
      omega
    · intro hall
      refine le_of_not_gt fun hlt ↦ ?_
      obtain ⟨i, hi, hne⟩ := Nat.find_spec h
      exact hne (hall i (by omega))
  · push Not at h
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    refine ⟨fun _ i _ ↦ ?_, fun _ ↦ hpos⟩
    by_contra hne
    exact hne (h i.natAbs i (Int.natCast_natAbs i).symm)

theorem distZ_eq_zero_iff {z z' : FullShiftSpace} : distZ z z' = 0 ↔ z = z' := by
  refine ⟨fun h0 ↦ funext fun i ↦ ?_, fun heq ↦ heq ▸ distZ_self z⟩
  have hle : distZ z z' ≤ (2 : ℝ) ^ (-((i.natAbs + 1 : ℕ) : ℤ)) := by
    rw [h0]; positivity
  have hi_abs : (i.natAbs : ℤ) = |i| := Int.natCast_natAbs i
  exact (distZ_le_two_pow_neg_iff.mp hle) i (by omega)

theorem distZ_ultrametric (z₁ z₂ z₃ : FullShiftSpace) :
    distZ z₁ z₃ ≤ max (distZ z₁ z₂) (distZ z₂ z₃) := by
  by_cases h12 : z₁ = z₂
  · subst h12; simp
  by_cases h23 : z₂ = z₃
  · subst h23; simp
  classical
  have hex12 : ∃ m : ℕ, ∃ i : ℤ, |i| = (m : ℤ) ∧ z₁ i ≠ z₂ i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h12
    exact ⟨i.natAbs, i, (Int.natCast_natAbs i).symm, hi⟩
  have hex23 : ∃ m : ℕ, ∃ i : ℤ, |i| = (m : ℤ) ∧ z₂ i ≠ z₃ i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h23
    exact ⟨i.natAbs, i, (Int.natCast_natAbs i).symm, hi⟩
  let m := min (Nat.find hex12) (Nat.find hex23)
  have h12_le : distZ z₁ z₂ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    simp only [distZ, hex12, ↓reduceDIte]
    rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff, Nat.cast_le]
    exact min_le_left _ _
  have h23_le : distZ z₂ z₃ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    simp only [distZ, hex23, ↓reduceDIte]
    rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff, Nat.cast_le]
    exact min_le_right _ _
  have h13_le : distZ z₁ z₃ ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
    rw [distZ_le_two_pow_neg_iff]
    intro i hi
    exact ((distZ_le_two_pow_neg_iff.mp h12_le) i hi).trans
      ((distZ_le_two_pow_neg_iff.mp h23_le) i hi)
  have hmax : max (distZ z₁ z₂) (distZ z₂ z₃) = (2 : ℝ) ^ (-(m : ℤ)) := by
    simp only [distZ, hex12, hex23, ↓reduceDIte, m]
    rcases le_total (Nat.find hex12) (Nat.find hex23) with hle | hge
    · rw [Nat.min_eq_left hle, max_eq_left]
      rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff, Nat.cast_le]
      exact hle
    · rw [Nat.min_eq_right hge, max_eq_right]
      rw [zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2), neg_le_neg_iff, Nat.cast_le]
      exact hge
  rwa [hmax]

/-! ### 2. The coding map `Φ : X → Z`, subshift `Y`, and pushforward measure `μ` -/

/-- The indicator map $\phi : X \to \{\alpha, \beta\}$ (`Bool`), taking value $\beta$ (`true`) on
$A = \mathrm{odometerTarget}$ and $\alpha$ (`false`) on $A^c$. -/
noncomputable def codingBit (x : OdometerSpace) : Bool := by
  classical exact decide (x ∈ odometerTarget)

@[simp, grind =]
theorem codingBit_eq_true_iff {x : OdometerSpace} :
    codingBit x = true ↔ x ∈ odometerTarget := by
  classical simp [codingBit]

@[simp, grind =]
theorem codingBit_eq_false_iff {x : OdometerSpace} :
    codingBit x = false ↔ x ∉ odometerTarget := by
  classical simp [codingBit]

/-- The coding map $\Phi : X \to Z$ defined by $\Phi(x)_n = \phi(T^n(x))$ for $n \in \mathbb{Z}$. -/
noncomputable def codingMap (x : OdometerSpace) : FullShiftSpace :=
  fun n : ℤ ↦ codingBit ((odometerMap.toEquiv ^ n) x)

@[simp, grind =]
theorem codingMap_apply (x : OdometerSpace) (n : ℤ) :
    codingMap x n = codingBit ((odometerMap.toEquiv ^ n) x) := rfl

theorem codingMap_apply_nat (x : OdometerSpace) (n : ℕ) :
    codingMap x (n : ℤ) = codingBit ((odometerMap^[n]) x) := by
  simp [codingMap, Equiv.Perm.coe_pow]

theorem codingMap_apply_neg_nat (x : OdometerSpace) (n : ℕ) :
    codingMap x (-(n : ℤ)) = codingBit ((odometerMap.symm^[n]) x) := by
  simp only [codingMap]
  congr 1
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, neg_add, zpow_add, zpow_neg_one, Function.iterate_succ_apply]
    change (odometerMap.toEquiv ^ (-(n : ℤ))) (odometerMap.symm x) =
      (odometerMap.symm^[n]) (odometerMap.symm x)
    exact ih (odometerMap.symm x)

/-- Semiconjugacy `\label{blah}`: $\sigma(\Phi(x)) = \Phi(T(x))$ for all $x \in X$. -/
theorem fullShiftMap_codingMap (x : OdometerSpace) :
    fullShiftMap (codingMap x) = codingMap (odometerMap x) := by
  ext n
  rw [fullShiftMap_apply, codingMap_apply, codingMap_apply]
  congr 1
  rw [zpow_add, zpow_one]
  rfl

theorem fullShiftMap_symm_codingMap (x : OdometerSpace) :
    fullShiftMap.symm (codingMap x) = codingMap (odometerMap.symm x) := by
  have h := congrArg fullShiftMap.symm (fullShiftMap_codingMap (odometerMap.symm x))
  simpa using h.symm

theorem measurable_codingMap : Measurable codingMap := by
  rw [measurable_pi_iff]
  intro n
  have hmeas_bit : Measurable codingBit := by
    intro s _
    have hpre : codingBit ⁻¹' s =
        (if @Decidable.decide (true ∈ s) (Classical.propDecidable _) then odometerTarget else ∅) ∪
          (if @Decidable.decide (false ∈ s) (Classical.propDecidable _) then
            odometerTargetᶜ else ∅) := by
      ext x
      cases hx : codingBit x
      · simp [hx, codingBit_eq_false_iff.mp hx]
      · simp [hx, codingBit_eq_true_iff.mp hx]
    rw [hpre]
    split_ifs <;> simp [isOpen_odometerTarget.measurableSet,
      isOpen_odometerTarget.measurableSet.compl]
  have hpow_cont : Continuous ⇑(odometerMap.toEquiv ^ n) := by
    induction n using Int.induction_on with
    | zero => simpa using continuous_id
    | succ k ih =>
      rw [zpow_add, zpow_one]
      exact ih.comp odometerMap.continuous
    | pred k ih =>
      rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
      exact ih.comp odometerMap.symm.continuous
  exact hmeas_bit.comp hpow_cont.measurable

/-- The subshift $Y = \overline{\Phi(X)} \subseteq Z$
(`SymbolicDynamics.FullShift.Subshift Bool ℤ`). -/
noncomputable def subshiftY : Subshift Bool ℤ :=
  Subshift.ofInvariantClosure (Set.range codingMap) (by
    intro g _ hmem
    rcases hmem with ⟨x, rfl⟩
    refine ⟨(odometerMap.toEquiv ^ g) x, ?_⟩
    ext n
    simp only [shift_apply, codingMap_apply]
    congr 1
    rw [add_comm g n, zpow_add]
    rfl)

@[simp, grind =]
theorem carrier_subshiftY : subshiftY.carrier = closure (Set.range codingMap) := rfl

theorem range_codingMap_subset_subshiftY : Set.range codingMap ⊆ subshiftY.carrier :=
  subset_closure

theorem mapsTo_fullShiftMap_subshiftY :
    Set.MapsTo fullShiftMap subshiftY.carrier subshiftY.carrier :=
  subshiftY.mapsTo (1 : ℤ)

theorem mapsTo_fullShiftMap_symm_subshiftY :
    Set.MapsTo fullShiftMap.symm subshiftY.carrier subshiftY.carrier :=
  subshiftY.mapsTo (-1 : ℤ)

/-- The all-$\beta$ fixed point $o$ belongs to $Y = \overline{\Phi(X)}$ (Section 4, line 342). -/
theorem allBeta_mem_subshiftY : allBeta ∈ subshiftY.carrier := by
  rw [carrier_subshiftY, mem_closure_iff]
  intro U hU hoU
  have hnhds : U ∈ 𝓝 allBeta := hU.mem_nhds hoU
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  obtain ⟨I, t, ht, hIt⟩ := hnhds
  let m : ℕ := I.sup Int.natAbs + 3
  let x : OdometerSpace := (odometerMap^[m]) allZero
  refine ⟨codingMap x, hIt fun k hk ↦ ?_, ⟨x, rfl⟩⟩
  have hk_mem := mem_of_mem_nhds (ht k)
  suffices hval : codingMap x k = allBeta k by rwa [hval]
  rw [allBeta, codingMap_apply, codingBit_eq_true_iff]
  refine Set.mem_iUnion₂.mpr ⟨2 * m, by omega, ?_⟩
  rw [mem_odometerBlock_iff]
  have hk_abs : k.natAbs < m := by
    have := Finset.le_sup (f := Int.natAbs) hk
    omega
  let j : ℕ := (k + (m : ℤ)).toNat
  have hj_lt : j < 2 * m := by omega
  refine ⟨j, hj_lt, ?_⟩
  have heq_zero : (odometerMap.symm^[j]) ((odometerMap.toEquiv ^ k) x) = allZero := by
    have h1 : (odometerMap.toEquiv ^ k) x =
        (odometerMap.toEquiv ^ (k + (m : ℤ))) allZero := by
      rw [zpow_add, zpow_natCast]
      rfl
    have h2 : (odometerMap.toEquiv ^ (k + (m : ℤ))) allZero =
        (odometerMap^[j]) allZero := by
      have hkm : k + (m : ℤ) = (j : ℤ) := by omega
      rw [hkm, zpow_natCast]
      rfl
    rw [h1, h2, odometerMap_symm_iterate_iterate]
  rw [heq_zero]
  exact mem_zeroCyl_iff.mpr fun _ _ ↦ rfl

/-- The pushforward probability measure $\mu = \Phi_* \nu$ on $Z$. -/
noncomputable def pushforwardMeasure : Measure FullShiftSpace :=
  odometerMeasure.map codingMap

theorem pushforwardMeasure_def : pushforwardMeasure = odometerMeasure.map codingMap := rfl

instance instIsProbabilityMeasurePushforwardMeasure :
    IsProbabilityMeasure pushforwardMeasure :=
  ⟨by rw [pushforwardMeasure, Measure.map_apply measurable_codingMap MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

theorem pushforwardMeasure_subshiftY :
    pushforwardMeasure subshiftY.carrier = 1 := by
  rw [pushforwardMeasure, Measure.map_apply measurable_codingMap subshiftY.isClosed.measurableSet]
  have huniv : codingMap ⁻¹' subshiftY.carrier = Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ, iff_true]
    exact range_codingMap_subset_subshiftY ⟨x, rfl⟩
  rw [huniv, measure_univ]

theorem measurePreserving_fullShiftMap_pushforwardMeasure :
    MeasurePreserving fullShiftMap pushforwardMeasure pushforwardMeasure := by
  refine ⟨fullShiftMap.continuous.measurable, ?_⟩
  rw [pushforwardMeasure, Measure.map_map fullShiftMap.continuous.measurable measurable_codingMap]
  have hcomp : (⇑fullShiftMap : FullShiftSpace → FullShiftSpace) ∘ codingMap =
      codingMap ∘ odometerMap := funext fullShiftMap_codingMap
  rw [hcomp, ← Measure.map_map measurable_codingMap odometerMap.continuous.measurable,
    measurePreserving_odometerMap.map_eq]

theorem ergodic_fullShiftMap_pushforwardMeasure :
    Ergodic fullShiftMap pushforwardMeasure := by
  refine Ergodic.of_preimage_eq measurePreserving_fullShiftMap_pushforwardMeasure
    fun s hs hpre ↦ ?_
  have hpre_x : odometerMap ⁻¹' (codingMap ⁻¹' s) = codingMap ⁻¹' s := by
    ext x
    simp only [Set.mem_preimage, ← fullShiftMap_codingMap]
    exact Set.ext_iff.mp hpre (codingMap x)
  have herg := ergodic_odometerMap.aeconst_set (measurable_codingMap hs).nullMeasurableSet
    (Filter.Eventually.of_forall fun x ↦ by rw [hpre_x])
  rw [eventuallyEmptyOrUniv_iff', ae_eq_empty, ae_eq_univ] at herg ⊢
  rw [pushforwardMeasure,
    Measure.map_apply measurable_codingMap hs,
    Measure.map_apply measurable_codingMap hs.compl]
  exact herg

/-- The Kolmogorov–Sinai entropy of $(Z, \sigma, \mu)$ is zero (`h_μ(σ) ≤ h_ν(T) = 0`). -/
theorem kolmogorovSinaiEntropy_fullShiftMap_pushforwardMeasure :
    kolmogorovSinaiEntropy fullShiftMap pushforwardMeasure = 0 := by
  have hle :=
    measurePreserving_fullShiftMap_pushforwardMeasure.kolmogorovSinaiEntropy_le_of_semiconj
      ⟨measurable_codingMap, rfl⟩
      (fun x ↦ (fullShiftMap_codingMap x).symm)
  rw [kolmogorovSinaiEntropy_odometerMap_eq_zero, nonpos_iff_eq_zero] at hle
  exact hle

/-- **Lemma `calc` (`\label{calc}`) on `(Z, μ)`**:
$\frac{5}{32} \le \mu([\beta]_Z) \le \frac{6}{32}$. -/
theorem pushforwardMeasure_cyl_beta_bounds :
    (5 : ℝ) / 32 ≤ pushforwardMeasure.real (wordCyl [true]) ∧
      pushforwardMeasure.real (wordCyl [true]) ≤ 6 / 32 := by
  have hpre : codingMap ⁻¹' wordCyl [true] = odometerTarget := by
    ext x
    simp only [Set.mem_preimage, mem_wordCyl_iff, List.length_singleton, Nat.lt_one_iff]
    refine ⟨fun h ↦ ?_, fun hx i hi ↦ ?_⟩
    · have h0 := h 0 rfl
      rw [codingMap_apply, Int.ofNat_zero, zpow_zero] at h0
      exact codingBit_eq_true_iff.mp h0
    · subst hi
      rw [codingMap_apply, Int.ofNat_zero, zpow_zero]
      exact codingBit_eq_true_iff.mpr hx
  have hmeas_eq : pushforwardMeasure.real (wordCyl [true]) =
      odometerMeasure.real odometerTarget := by
    rw [Measure.real, Measure.real, pushforwardMeasure,
      Measure.map_apply measurable_codingMap (measurableSet_wordCyl [true]), hpre]
  rw [hmeas_eq]
  exact odometerTarget_measure_bounds


end Papers.arxiv_2601_19058
