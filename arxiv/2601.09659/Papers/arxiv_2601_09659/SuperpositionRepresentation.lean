module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel de Carvalho, "On the Kolmogorov
   Superposition Theorem and Regular Means", arXiv:2601.09659, https://arxiv.org/abs/2601.09659.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Defs
public import Papers.arxiv_2601_09659.ContinuityStability
public import Papers.arxiv_2601_09659.RegularMeans

import PaperLib.Analysis.Approximation.KolmogorovSuperposition.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.TietzeExtension

/-!
# Kolmogorov–Lorentz Superposition Theorem and Regular Means

This module formalizes Section 2.1 of Miguel de Carvalho, *On the Kolmogorov
Superposition Theorem and Regular Means* (`arXiv:2601.09659`):

1. **Kolmogorov–Lorentz superposition representation (`\label{KLAT}`, Theorem 1)**: formalizes
   `HasKolmogorovLorentzRep n A f` (`\label{KLAT2}`, with monotone continuous inner functions `gⱼ`,
   matching Lorentz 1996 Chapter 17 Theorem 1.1) and the strictly increasing variant
   `HasStrictKolmogorovLorentzRep n A f`, bridges to `ContinuousMap.kolmogorovEval` via
   `hasKolmogorovLorentzRep_iff_exists_kolmogorovEval`, proves the base cases `n = 0` and `n = 1`
   and the explicit superposition realization of every strictly increasing regular mean `M_g` on
   `[a, b]^n` (Section 2.1, lines 170–174: `wᵢ = 1/n`, `gⱼ = g̃`,
   `l(y) = (2n + 1)⁻¹ g̃⁻¹(y)`), and proves the **full Theorem 1** for all
   dimensions `n : ℕ` and all compact sets `A ⊂ ℝ^n` (`hasKolmogorovLorentzRep_of_isCompact` and
   `hasKolmogorovLorentzRep_of_continuous`).
2. **Characterization of regular means (`\label{KLATC}`, Corollary 3)**: formalized in
   `Papers.arxiv_2601_09659.RegularMeanCharacterization`.

## Main declarations

* `Papers.arxiv_2601_09659.HasKolmogorovLorentzRep`: the Kolmogorov–Lorentz superposition
  representation with continuous outer function `l` and monotone continuous
  inner functions `gⱼ`.
* `Papers.arxiv_2601_09659.HasStrictKolmogorovLorentzRep`: the strict-monotonicity variant with
  `StrictMono (g j)`.
* `Papers.arxiv_2601_09659.HasStrictKolmogorovLorentzRep.to_hasKolmogorovLorentzRep`,
  `Papers.arxiv_2601_09659.hasKolmogorovLorentzRep_iff_exists_kolmogorovEval`: conversion from
  strict to monotone superposition and equivalence with `ContinuousMap.kolmogorovEval`.
* `Papers.arxiv_2601_09659.hasStrictKolmogorovLorentzRep_zero`,
  `Papers.arxiv_2601_09659.hasStrictKolmogorovLorentzRep_one`,
  `Papers.arxiv_2601_09659.hasKolmogorovLorentzRep_zero`,
  `Papers.arxiv_2601_09659.hasKolmogorovLorentzRep_one`: unconditional proofs for `n = 0, 1`.
* `Papers.arxiv_2601_09659.hasStrictKolmogorovLorentzRep_regularMean_Icc`,
  `Papers.arxiv_2601_09659.hasKolmogorovLorentzRep_regularMean_Icc`: unconditional proofs that
  every strictly increasing regular mean on `[a, b]^n` explicitly realizes the Kolmogorov–Lorentz
  superposition formula (Section 2.1, lines 170–174).
* `Papers.arxiv_2601_09659.hasKolmogorovLorentzRep_of_isCompact`,
  `Papers.arxiv_2601_09659.hasKolmogorovLorentzRep_of_continuous`: **Theorem 1**
  in full generality for every `n : ℕ`, every compact `A ⊂ ℝ^n`, and every continuous `f : A → ℝ`.
* `Papers.arxiv_2601_09659.exists_kolmogorovLorentzRep_unitCube_two_witness`,
  `Papers.arxiv_2601_09659.hasStrictKolmogorovLorentzRep_geometric_two_witness`: non-degenerate
  two-dimensional witnesses (`x₀ x₁` on `[0, 1]^2` and the geometric mean on `[1, 2]^2`).
-/

public section

namespace Papers.arxiv_2601_09659

open Filter Finset Set
open scoped Topology

/-- The Kolmogorov–Lorentz superposition representation from Theorem 1 (`\label{KLAT}`,
Equation `\label{KLAT2}`): `f(x) = ∑_{j=1}^{2n+1} l(∑_{i=1}^n w_i g_j(x_i))` on `A ⊆ ℝ^n`
with continuous `l`, continuous monotone nondecreasing ("increasing") `g_j`, and weights `w_i ≥ 0`,
`∑ w_i ≤ 1`. -/
def HasKolmogorovLorentzRep (n : ℕ) (A : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (l : ℝ → ℝ) (g : Fin (2 * n + 1) → ℝ → ℝ) (w : Fin n → ℝ),
    Continuous l ∧ (∀ j, Continuous (g j)) ∧ (∀ j, Monotone (g j)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i : Fin n, w i ≤ 1) ∧
      ∀ x ∈ A, f x = ∑ j : Fin (2 * n + 1), l (∑ i : Fin n, w i * g j (x i))

/-- Unfolding equivalence for `HasKolmogorovLorentzRep`. -/
theorem hasKolmogorovLorentzRep_iff (n : ℕ) (A : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    HasKolmogorovLorentzRep n A f ↔
      ∃ (l : ℝ → ℝ) (g : Fin (2 * n + 1) → ℝ → ℝ) (w : Fin n → ℝ),
        Continuous l ∧ (∀ j, Continuous (g j)) ∧ (∀ j, Monotone (g j)) ∧
          (∀ i, 0 ≤ w i) ∧ (∑ i : Fin n, w i ≤ 1) ∧
          ∀ x ∈ A, f x = ∑ j : Fin (2 * n + 1), l (∑ i : Fin n, w i * g j (x i)) :=
  Iff.rfl

/-- Strict-monotonicity variant of `HasKolmogorovLorentzRep` requiring `StrictMono (g j)`. -/
def HasStrictKolmogorovLorentzRep (n : ℕ) (A : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (l : ℝ → ℝ) (g : Fin (2 * n + 1) → ℝ → ℝ) (w : Fin n → ℝ),
    Continuous l ∧ (∀ j, Continuous (g j)) ∧ (∀ j, StrictMono (g j)) ∧
      (∀ i, 0 ≤ w i) ∧ (∑ i : Fin n, w i ≤ 1) ∧
      ∀ x ∈ A, f x = ∑ j : Fin (2 * n + 1), l (∑ i : Fin n, w i * g j (x i))

/-- Unfolding equivalence for `HasStrictKolmogorovLorentzRep`. -/
theorem hasStrictKolmogorovLorentzRep_iff (n : ℕ) (A : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) :
    HasStrictKolmogorovLorentzRep n A f ↔
      ∃ (l : ℝ → ℝ) (g : Fin (2 * n + 1) → ℝ → ℝ) (w : Fin n → ℝ),
        Continuous l ∧ (∀ j, Continuous (g j)) ∧ (∀ j, StrictMono (g j)) ∧
          (∀ i, 0 ≤ w i) ∧ (∑ i : Fin n, w i ≤ 1) ∧
          ∀ x ∈ A, f x = ∑ j : Fin (2 * n + 1), l (∑ i : Fin n, w i * g j (x i)) :=
  Iff.rfl

/-- Every strict Kolmogorov–Lorentz superposition representation satisfies
`HasKolmogorovLorentzRep`. -/
theorem HasStrictKolmogorovLorentzRep.to_hasKolmogorovLorentzRep
    {n : ℕ} {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (h : HasStrictKolmogorovLorentzRep n A f) : HasKolmogorovLorentzRep n A f := by
  rcases h with ⟨l, g, w, hl, hg_cont, hg_mono, hw_nonneg, hw_sum, hrep⟩
  exact ⟨l, g, w, hl, hg_cont, fun j ↦ (hg_mono j).monotone, hw_nonneg, hw_sum, hrep⟩

/-- Equivalence between `HasKolmogorovLorentzRep` and evaluation via
`ContinuousMap.kolmogorovEval`. -/
theorem hasKolmogorovLorentzRep_iff_exists_kolmogorovEval
    (n : ℕ) (A : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    HasKolmogorovLorentzRep n A f ↔
      ∃ (l : ℝ → ℝ) (g : Fin (2 * n + 1) → ℝ → ℝ) (w : Fin n → ℝ),
        Continuous l ∧ (∀ j, Continuous (g j)) ∧ (∀ j, Monotone (g j)) ∧
          (∀ i, 0 ≤ w i) ∧ (∑ i : Fin n, w i ≤ 1) ∧
          ∀ x ∈ A, f x =
            ContinuousMap.kolmogorovEval (fun _ ↦ l) (fun j i t ↦ w i * g j t) x := by
  simp only [HasKolmogorovLorentzRep, ContinuousMap.kolmogorovEval_apply]

/-- Strict Kolmogorov–Lorentz superposition representation in dimension `n = 0`. -/
theorem hasStrictKolmogorovLorentzRep_zero (A : Set (Fin 0 → ℝ)) (f : (Fin 0 → ℝ) → ℝ) :
    HasStrictKolmogorovLorentzRep 0 A f := by
  refine ⟨fun _ ↦ f Fin.elim0, fun _ ↦ id, Fin.elim0, continuous_const,
    fun _ ↦ continuous_id, fun _ ↦ strictMono_id, fun i ↦ Fin.elim0 i, by simp, fun x _ ↦ ?_⟩
  rw [Subsingleton.elim x Fin.elim0]
  simp

/-- Theorem 1 holds unconditionally in dimension `n = 0`. -/
theorem hasKolmogorovLorentzRep_zero (A : Set (Fin 0 → ℝ)) (f : (Fin 0 → ℝ) → ℝ) :
    HasKolmogorovLorentzRep 0 A f :=
  (hasStrictKolmogorovLorentzRep_zero A f).to_hasKolmogorovLorentzRep

/-- Strict Kolmogorov–Lorentz superposition representation for globally continuous functions in
dimension `n = 1`. -/
theorem hasStrictKolmogorovLorentzRep_one (A : Set (Fin 1 → ℝ)) {f : (Fin 1 → ℝ) → ℝ}
    (hf : Continuous f) :
    HasStrictKolmogorovLorentzRep 1 A f := by
  refine ⟨fun y ↦ (3 : ℝ)⁻¹ * f (fun _ ↦ y), fun _ ↦ id, fun _ ↦ 1, ?_,
    fun _ ↦ continuous_id, fun _ ↦ strictMono_id, fun _ ↦ zero_le_one, by simp, fun x _ ↦ ?_⟩
  · exact continuous_const.mul (hf.comp (continuous_pi fun _ ↦ continuous_id))
  · have hx_eq : (fun _ : Fin 1 ↦ x 0) = x := by
      ext i
      fin_cases i
      rfl
    simp only [Fin.sum_univ_one, one_mul, id_eq, hx_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    norm_num
    ring

/-- Theorem 1 holds unconditionally for globally continuous functions in
dimension `n = 1`. -/
theorem hasKolmogorovLorentzRep_one (A : Set (Fin 1 → ℝ)) {f : (Fin 1 → ℝ) → ℝ}
    (hf : Continuous f) :
    HasKolmogorovLorentzRep 1 A f :=
  (hasStrictKolmogorovLorentzRep_one A hf).to_hasKolmogorovLorentzRep

/-- Global strictly increasing continuous extension `g̃(x) = extendIcc hab g x + min 0 (x - a) +
max 0 (x - b)` of `g : C(Set.Icc a b, ℝ)` (`a ≤ b`) to `ℝ`. -/
private noncomputable def globalExtendIcc {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) (x : ℝ) :
    ℝ :=
  extendIcc hab g x + min 0 (x - a) + max 0 (x - b)

private lemma globalExtendIcc_eq_of_mem {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    globalExtendIcc hab g x = g ⟨x, hx⟩ := by
  dsimp [globalExtendIcc]
  rw [extendIcc_eq_of_mem hab g hx, min_eq_left (sub_nonneg.mpr hx.1),
    max_eq_left (sub_nonpos.mpr hx.2), add_zero, add_zero]

private lemma continuous_globalExtendIcc {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) :
    Continuous (globalExtendIcc hab g) := by
  have hext : Continuous (fun x ↦ extendIcc hab g x) := by
    simp only [extendIcc_apply]
    exact g.continuous.comp (Continuous.subtype_mk
      (continuous_const.max (continuous_const.min continuous_id)) _)
  exact (hext.add (continuous_const.min (continuous_id.sub continuous_const))).add
    (continuous_const.max (continuous_id.sub continuous_const))

private lemma monotone_extendIcc {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ))
    (hg : StrictMono g) :
    Monotone (extendIcc hab g) := by
  intro x y hxy
  rw [extendIcc_apply, extendIcc_apply]
  exact hg.monotone (Subtype.mk_le_mk.mpr (max_le_max_left a (min_le_min_left b hxy)))

private lemma strictMono_globalExtendIcc {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ))
    (hg : StrictMono g) :
    StrictMono (globalExtendIcc hab g) := by
  intro x y hxy
  have h1 : extendIcc hab g x ≤ extendIcc hab g y := monotone_extendIcc hab g hg hxy.le
  have h2 : min 0 (x - a) ≤ min 0 (y - a) := min_le_min_left 0 (sub_le_sub_right hxy.le a)
  have h3 : max 0 (x - b) ≤ max 0 (y - b) := max_le_max_left 0 (sub_le_sub_right hxy.le b)
  dsimp [globalExtendIcc]
  by_cases hxa : x < a
  · have h2_lt : min 0 (x - a) < min 0 (y - a) := by
      rw [min_eq_right (by linarith)]
      exact lt_min (by linarith) (by linarith)
    linarith
  · push Not at hxa
    by_cases hby : b < y
    · have h3_lt : max 0 (x - b) < max 0 (y - b) := by
        rw [max_eq_right (sub_nonneg.mpr hby.le)]
        exact max_lt (by linarith) (by linarith)
      linarith
    · push Not at hby
      have h1_lt : extendIcc hab g x < extendIcc hab g y := by
        rw [extendIcc_apply, extendIcc_apply]
        refine hg (Subtype.mk_lt_mk.mpr ?_)
        simp only [min_eq_right (hxy.le.trans hby), min_eq_right hby,
          max_eq_right hxa, max_eq_right (hxa.trans hxy.le)]
        exact hxy
      linarith

private lemma range_globalExtendIcc {a b : ℝ} (hab : a ≤ b) (g : C(Set.Icc a b, ℝ)) :
    globalExtendIcc hab g '' Set.univ = Set.univ := by
  ext y
  simp only [Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
  let ga := g ⟨a, Set.left_mem_Icc.mpr hab⟩
  let gb := g ⟨b, Set.right_mem_Icc.mpr hab⟩
  let u := min a (a + (y - ga))
  let v := max b (b + (y - gb))
  have huv : u ≤ v := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
  have hgu : globalExtendIcc hab g u ≤ y := by
    by_cases h : y ≤ ga
    · have hu_le_a : u ≤ a := min_le_left _ _
      have hu_le_b : u ≤ b := hu_le_a.trans hab
      have hext_u : extendIcc hab g u = ga := by
        rw [extendIcc_apply]
        congr 1
        ext
        simp only [min_eq_right hu_le_b, max_eq_left hu_le_a]
      dsimp [globalExtendIcc]
      rw [hext_u, min_eq_right (sub_nonpos.mpr hu_le_a), max_eq_left (sub_nonpos.mpr hu_le_b)]
      have hu_le2 : u ≤ a + (y - ga) := min_le_right _ _
      linarith
    · push Not at h
      have hu_eq : u = a := min_eq_left (by linarith)
      rw [hu_eq, globalExtendIcc_eq_of_mem hab g (Set.left_mem_Icc.mpr hab)]
      exact h.le
  have hgv : y ≤ globalExtendIcc hab g v := by
    by_cases h : gb ≤ y
    · have hb_le_v : b ≤ v := le_max_left _ _
      have ha_le_v : a ≤ v := hab.trans hb_le_v
      have hext_v : extendIcc hab g v = gb := by
        rw [extendIcc_apply]
        congr 1
        ext
        simp only [min_eq_left hb_le_v, max_eq_right hab]
      dsimp [globalExtendIcc]
      rw [hext_v, min_eq_left (sub_nonneg.mpr ha_le_v), max_eq_right (sub_nonneg.mpr hb_le_v)]
      have hv_ge2 : b + (y - gb) ≤ v := le_max_right _ _
      linarith
    · push Not at h
      have hv_eq : v = b := max_eq_left (by linarith)
      rw [hv_eq, globalExtendIcc_eq_of_mem hab g (Set.right_mem_Icc.mpr hab)]
      exact h.le
  obtain ⟨x, _, hgx⟩ := intermediate_value_Icc huv (continuous_globalExtendIcc hab g).continuousOn
    ⟨hgu, hgv⟩
  exact ⟨x, hgx⟩

/-- **Explicit strict superposition representation of regular means (Section 2.1, lines 170–174)**:
every regular mean `M_g` generated by a strictly increasing continuous function `g` on `[a, b]`
(`1 ≤ n`) admits the strict Kolmogorov–Lorentz representation with weights `wᵢ = 1/n`, strictly
increasing inner functions `gⱼ = g̃`, and outer function `l(y) = (2n + 1)⁻¹ g̃⁻¹(y)`. -/
theorem hasStrictKolmogorovLorentzRep_regularMean_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (g : C(Set.Icc a b, ℝ)) (hg : StrictMono g) :
    HasStrictKolmogorovLorentzRep n (tupleDomain (Set.Icc a b) n)
      (regularMean (Set.Icc a b) (extendIcc hab g) n) := by
  let gExt := globalExtendIcc hab g
  have hgExt_cont : Continuous gExt := continuous_globalExtendIcc hab g
  have hgExt_mono : StrictMono gExt := strictMono_globalExtendIcc hab g hg
  have hgExt_gen : IsRegularGenerator Set.univ gExt :=
    IsRegularGenerator.mk' Set.ordConnected_univ Set.univ_nonempty hgExt_cont.continuousOn
      (Or.inl (hgExt_mono.strictMonoOn _))
  have hgExt_range : gExt '' Set.univ = Set.univ := range_globalExtendIcc hab g
  let gInv := Real.invOnSet gExt Set.univ
  have hgInv_cont : Continuous gInv := by
    rw [← continuousOn_univ, ← hgExt_range]
    exact Real.continuousOn_invOnSet hgExt_gen.ordConnected.convex hgExt_gen.continuousOn
      hgExt_gen.strictMonoOrAnti
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h2n1_pos : (0 : ℝ) < (2 * n + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun y ↦ ((2 * n + 1 : ℕ) : ℝ)⁻¹ * gInv y, fun _ ↦ gExt, fun _ ↦ (n : ℝ)⁻¹,
    continuous_const.mul hgInv_cont, fun _ ↦ hgExt_cont, fun _ ↦ hgExt_mono,
    fun _ ↦ inv_nonneg.mpr hn_pos.le, ?_, fun x hx ↦ ?_⟩
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn_pos.ne', le_refl]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel_left₀ h2n1_pos.ne']
    have hmean_eq : ∑ i : Fin n, (n : ℝ)⁻¹ * gExt (x i) =
        TauCeti.finiteMean ℝ (fun i ↦ extendIcc hab g (x i)) := by
      rw [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hxi : x i ∈ Set.Icc a b := mem_tupleDomain_iff.mp hx i
      dsimp [gExt]
      rw [globalExtendIcc_eq_of_mem hab g hxi, extendIcc_eq_of_mem hab g hxi]
    rw [hmean_eq]
    have hg_gen := isRegularGenerator_extendIcc hab g hg
    have hm_mem : regularMean (Set.Icc a b) (extendIcc hab g) n x ∈ Set.Icc a b :=
      regularMean_mem hg_gen hn hx
    have hgm := apply_regularMean hg_gen hn hx
    dsimp [gInv, gExt]
    rw [← hgm, extendIcc_eq_of_mem hab g hm_mem, ← globalExtendIcc_eq_of_mem hab g hm_mem]
    exact (Real.invOnSet_apply_of_injOn hgExt_mono.injective.injOn (Set.mem_univ _)).symm

/-- **Explicit superposition representation of regular means (Section 2.1, lines 170–174)**:
every regular mean `M_g` generated by a strictly increasing continuous function `g` on `[a, b]`
(`1 ≤ n`) admits the Kolmogorov–Lorentz representation. -/
theorem hasKolmogorovLorentzRep_regularMean_Icc {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (g : C(Set.Icc a b, ℝ)) (hg : StrictMono g) :
    HasKolmogorovLorentzRep n (tupleDomain (Set.Icc a b) n)
      (regularMean (Set.Icc a b) (extendIcc hab g) n) :=
  (hasStrictKolmogorovLorentzRep_regularMean_Icc hab hn g hg).to_hasKolmogorovLorentzRep

/-- **Theorem 1 (`\label{KLAT}`, Kolmogorov–Lorentz Superposition Theorem)**: every function
`f : (Fin n → ℝ) → ℝ` continuous on a compact set `A ⊂ ℝ^n` admits a Kolmogorov–Lorentz
superposition representation `HasKolmogorovLorentzRep n A f` with continuous outer function `l`,
continuous monotone nondecreasing ("increasing") inner functions `gⱼ`, and weights `wᵢ ≥ 0`,
`∑ᵢ wᵢ ≤ 1`. -/
theorem hasKolmogorovLorentzRep_of_isCompact {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsCompact A)
    {f : (Fin n → ℝ) → ℝ} (hf : ContinuousOn f A) :
    HasKolmogorovLorentzRep n A f := by
  by_cases hn : n = 0
  · subst hn
    exact hasKolmogorovLorentzRep_zero A f
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    let fA : C(A, ℝ) := ⟨fun x ↦ f x.1, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨fExt, hfExt⟩ := fA.exists_restrict_eq hA.isClosed
    have hfExt_eq : ∀ x ∈ A, fExt x = f x := fun x hx ↦
      congrArg (fun h : C(A, ℝ) ↦ h ⟨x, hx⟩) hfExt
    obtain ⟨R, hR⟩ := hA.isBounded.subset_closedBall (0 : Fin n → ℝ)
    let M : ℝ := max 1 R
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hab : -M < M := by linarith
    have hmem_Icc : ∀ x ∈ A, ∀ i : Fin n, x i ∈ Set.Icc (-M) M := fun x hx i ↦
      abs_le.mp ((norm_le_pi_norm x i).trans
        ((mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_right _ _)))
    let fCube : C(Fin n → Set.Icc (-M) M, ℝ) :=
      ⟨fun y ↦ fExt (fun i ↦ (y i).1), fExt.continuous.comp
        (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i))⟩
    obtain ⟨ψ₀, μ, hmono, _, hμ_pos, hμ_sum, hrep⟩ := Analysis.kolmogorov_superposition_cube hn1 hab
    obtain ⟨Φ, hΦ⟩ := hrep fCube
    let g : Fin (2 * n + 1) → ℝ → ℝ := fun q t ↦ ψ₀ q (Set.projIcc (-M) M hab.le t)
    refine ⟨Φ, g, μ, Φ.continuous, fun q ↦ (ψ₀ q).continuous.comp continuous_projIcc,
      fun q ↦ (hmono q).comp (Set.monotone_projIcc hab.le),
      fun i ↦ (hμ_pos i).le, hμ_sum, fun x hx ↦ ?_⟩
    let y : Fin n → Set.Icc (-M) M := fun i ↦ ⟨x i, hmem_Icc x hx i⟩
    have hg_eq : ∀ q i, g q (x i) = ψ₀ q (y i) := fun q i ↦ by
      dsimp [g, y]
      rw [Set.projIcc_of_mem hab.le (hmem_Icc x hx i)]
    rw [← hfExt_eq x hx]
    have hcube_eq : fExt x = fCube y := by
      dsimp [fCube, y]
    rw [hcube_eq, hΦ y]
    simp_rw [hg_eq]

/-- **Theorem 1 for globally continuous functions**: every globally continuous
function `f : (Fin n → ℝ) → ℝ` admits a Kolmogorov–Lorentz superposition representation on any
compact set `A ⊂ ℝ^n`. -/
theorem hasKolmogorovLorentzRep_of_continuous {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsCompact A)
    {f : (Fin n → ℝ) → ℝ} (hf : Continuous f) :
    HasKolmogorovLorentzRep n A f :=
  hasKolmogorovLorentzRep_of_isCompact hA hf.continuousOn

/-- Non-degenerate two-dimensional witness for Theorem 1: on the nonempty compact
unit square `A = [0, 1]^2`, the continuous bilinear product `f(x₀, x₁) = x₀ x₁` satisfies
`HasKolmogorovLorentzRep 2 A f`. -/
theorem exists_kolmogorovLorentzRep_unitCube_two_witness :
    let A : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    IsCompact A ∧ A.Nonempty ∧ ContinuousOn f A ∧ HasKolmogorovLorentzRep 2 A f := by
  intro A f
  have hA_eq : A = Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [A, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  have hA_compact : IsCompact A := hA_eq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hA_ne : A.Nonempty := ⟨fun _ ↦ 0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hf_cont : ContinuousOn f A := ((continuous_apply 0).mul (continuous_apply 1)).continuousOn
  exact ⟨hA_compact, hA_ne, hf_cont, hasKolmogorovLorentzRep_of_isCompact hA_compact hf_cont⟩

/-- Non-degenerate two-dimensional witness for the explicit regular-mean superposition
representation (`hasStrictKolmogorovLorentzRep_regularMean_Icc`): instantiating `g(t) = log t` on
the nonempty square `[1, 2]^2` yields a strict Kolmogorov–Lorentz representation of the geometric
mean `(x₀ x₁)^{1/2}`. -/
theorem hasStrictKolmogorovLorentzRep_geometric_two_witness :
    let A : Set (Fin 2 → ℝ) := tupleDomain (Set.Icc (1 : ℝ) 2) 2
    let gLog : C(Set.Icc (1 : ℝ) 2, ℝ) :=
      ⟨fun t ↦ Real.log t.1,
        ContinuousOn.comp_continuous Real.continuousOn_log continuous_subtype_val
          fun t ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one t.2.1)⟩
    A.Nonempty ∧ StrictMono gLog ∧
      HasStrictKolmogorovLorentzRep 2 A
        (regularMean (Set.Icc (1 : ℝ) 2) (extendIcc (by norm_num : (1 : ℝ) ≤ 2) gLog) 2) ∧
      HasStrictKolmogorovLorentzRep 2 A (fun x ↦ (x 0 * x 1) ^ ((2 : ℝ)⁻¹)) := by
  intro A gLog
  have hab : (1 : ℝ) ≤ 2 := by norm_num
  have hA_ne : A.Nonempty := ⟨fun _ ↦ 1, fun _ ↦ ⟨le_rfl, hab⟩⟩
  have hgLog_mono : StrictMono gLog := fun t₁ t₂ hlt ↦
    Real.log_lt_log (lt_of_lt_of_le zero_lt_one t₁.2.1) (Subtype.mk_lt_mk.mp hlt)
  have hrep := hasStrictKolmogorovLorentzRep_regularMean_Icc hab (by decide : 1 ≤ 2) gLog hgLog_mono
  refine ⟨hA_ne, hgLog_mono, hrep, ?_⟩
  rcases hrep with ⟨l, g, w, hl, hg_cont, hg_mono, hw_nonneg, hw_sum, hval⟩
  refine ⟨l, g, w, hl, hg_cont, hg_mono, hw_nonneg, hw_sum, fun x hx ↦ ?_⟩
  have hx0 : x 0 ∈ Set.Icc (1 : ℝ) 2 := mem_tupleDomain_iff.mp hx 0
  have hx1 : x 1 ∈ Set.Icc (1 : ℝ) 2 := mem_tupleDomain_iff.mp hx 1
  have hprod_ge : 1 ≤ x 0 * x 1 := by nlinarith [hx0.1, hx1.1]
  have hprod_le : x 0 * x 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
    have h4 : x 0 * x 1 ≤ 4 := by nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]
    norm_num at h4 ⊢
    exact h4
  have hm_ge : 1 ≤ (x 0 * x 1) ^ ((2 : ℝ)⁻¹) := Real.one_le_rpow hprod_ge (by norm_num)
  have hm_le : (x 0 * x 1) ^ ((2 : ℝ)⁻¹) ≤ 2 := by
    calc
      (x 0 * x 1) ^ ((2 : ℝ)⁻¹) ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hprod_le (by norm_num)
      _ = 2 := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
  have hg_gen := isRegularGenerator_extendIcc hab gLog hgLog_mono
  have hmean_eq :
      regularMean (Set.Icc (1 : ℝ) 2) (extendIcc hab gLog) 2 x = (x 0 * x 1) ^ ((2 : ℝ)⁻¹) := by
    rw [regularMean_eq_iff hg_gen (by decide : 1 ≤ 2) hx ⟨hm_ge, hm_le⟩]
    rw [extendIcc_eq_of_mem hab gLog ⟨hm_ge, hm_le⟩]
    simp only [gLog, ContinuousMap.coe_mk, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin,
      smul_eq_mul, Fin.sum_univ_two]
    rw [extendIcc_eq_of_mem hab gLog hx0, extendIcc_eq_of_mem hab gLog hx1]
    dsimp [gLog]
    rw [Real.log_rpow (by positivity), Real.log_mul (by linarith [hx0.1]) (by linarith [hx1.1])]
  dsimp only
  rw [← hmean_eq]
  exact hval x hx

end Papers.arxiv_2601_09659
