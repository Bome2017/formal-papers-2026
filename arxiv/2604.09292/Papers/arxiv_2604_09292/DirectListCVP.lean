module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Étienne Burle, Aleksei Udovenko,
   "Cross-Paradigm Models of Restricted Syndrome Decoding with Application to CROSS",
   arXiv:2604.09292 (v1), https://arxiv.org/abs/2604.09292v1, DOI:
   https://doi.org/10.1007/978-3-032-22695-2_7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2604_09292/README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2604_09292.CodeLattice
public import Papers.arxiv_2604_09292.PrelimReductions

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Direct Reduction of Restricted Syndrome Decoding to List-CVP

Formalizes Sections 5.1–5.4 (`sec:list-cvp`) of `main.tex`
(`arXiv:2604.09292v1`) under standard Lean axioms:

1. **Affine diameter (`affineDiameter`)**: exact minimum over nonzero scalars and shifts of the
   maximum lifted coordinate of `a * E + b`, equivalence with the difference-based optimization
   over `a ≠ 0` and `x₀ ∈ E`, attainment with `0 ∈ a * E + b`, exact values `0` (`|E| = 1`) and
   `1` (`|E| = 2`), and general lower bound `|E| - 1 ≤ D_E`.
2. **Direct `List-CVP` reduction (`directCVPLattice`, `directCVPTarget`, `directCVPEmbed`,
   `directCVPRecover`, `directCVPRecoverReal`)**: embedding of syndrome solutions into the
   Construction-A code lattice `ℒ(C)` of covolume `p ^ (n - k)` with exact Euclidean distance to
   `v = μ - ℤ(a)`, linear-time left inverse, candidate-list filtering, planted uniform error
   success probability `errorBallProb`, and multiplicative randomization over primitive-root
   subgroups `rootPowers ω z`.
3. **Affine-diameter `List-CVP` specialization (`affineDiameter_listCVP_reduction`)**:
   deterministic (`ρ = 1`) reduction at center `D_E / 2` and radius `√n * D_E / 2` over the
   invariant lattice `directCVPLattice (affineShiftH H a) = directCVPLattice H` of covolume
   `p ^ (n - k)`.
4. **Mean-squared distance minimization (`restrictionMean`, `restrictionVariance`)**: Bochner
   integral expectation formula over `Measure.uniformOfFinset`, bias-variance decomposition
   `n * restrictionVariance E + n * (μ - restrictionMean E) ^ 2`, and unique global minimization
   at `restrictionMean E` for `0 < n`.

## Main declarations
- `affineDiameter`, `affineDiameter_eq_inf_sub`, `exists_affineShift_le_affineDiameter`,
  `affineDiameter_eq_zero_of_card_eq_one`, `affineDiameter_eq_one_of_card_eq_two`,
  `card_sub_one_le_affineDiameter`
- `directCVPLattice`, `directCVPTarget`, `directCVPEmbed`, `directCVPRecover`,
  `directCVPRecoverReal`, `directCVPFilterList`, `exists_direct_listCVP_embedding`,
  `errorBallProb_eq_uniformOfFinset_image_int`, `planted_listCVP_prob_eq_errorBallProb`,
  `multRand_listCVP_recover_prob_ge_errorBallProb`
- `errorBallProb_affineShiftE_eq_one`, `directCVPLattice_affineShiftH`,
  `affineDiameterRecoverFinset`, `affineDiameter_listCVP_reduction`
- `restrictionMean`, `restrictionVariance`, `integral_sq_dist_uniformOfFinset`,
  `integral_sq_dist_eq_variance_add_sq`, `integral_sq_dist_min_at_restrictionMean`,
  `integral_sq_dist_eq_min_iff`

## Source correspondence
- Section 5.1 (`sec:affine-diameter`, `main.tex:869-900`, `eq:ad-minmax`): `affineDiameter` and
  difference-form remark (`main.tex:882-889`), sharp bounds (`main.tex:893-895, 907`).
- Section 5.2 (`sec:listcvp-general-reduction`, `st:ressd-to-lattice`, `st:list-cvp-reduction`,
  `main.tex:935-993, 1006-1010`): `exists_direct_listCVP_embedding`,
  `directCVPFilterList_subset_resSDSolutions`, `planted_listCVP_prob_eq_errorBallProb`,
  `multRand_listCVP_recover_prob_ge_errorBallProb`.
- Section 5.3 (`sec:listcvp-aff-diam`, `main.tex:1018-1028`): `errorBallProb_affineShiftE_eq_one`,
  `affineDiameter_listCVP_reduction`.
- Section 5.4 (`sec:listcvp-mean-median`, `st:mean-squared`, `main.tex:1054-1074`):
  `integral_sq_dist_uniformOfFinset`, `integral_sq_dist_eq_variance_add_sq`,
  `integral_sq_dist_min_at_restrictionMean`, `integral_sq_dist_eq_min_iff`.

## Formalization Notes
None in Sections 5.1–5.4.
-/

public section

namespace Papers.arxiv_2604_09292

open Matrix Finset TauCeti MeasureTheory ProbabilityTheory
open scoped ENNReal

section AffineDiameter

/-- The affine diameter of a nonempty subset `E ⊆ ZMod p`, defined as the minimum over all
nonzero scalars `a` and shifts `b` in `ZMod p` of `max_{x ∈ E} (a * x + b).val`. -/
def affineDiameter {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p)) (hE : E.Nonempty) : ℕ :=
  ((Finset.univ.filter fun a : ZMod p ↦ a ≠ 0) ×ˢ (Finset.univ : Finset (ZMod p))).inf'
    ⟨(1, 0), by simp⟩ fun ab ↦ E.sup' hE fun x ↦ (ab.1 * x + ab.2).val

/-- Definitional unfolding of `affineDiameter`. -/
theorem affineDiameter_def {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p)) (hE : E.Nonempty) :
    affineDiameter E hE =
      ((Finset.univ.filter fun a : ZMod p ↦ a ≠ 0) ×ˢ (Finset.univ : Finset (ZMod p))).inf'
        ⟨(1, 0), by simp⟩ fun ab ↦ E.sup' hE fun x ↦ (ab.1 * x + ab.2).val := by rfl

/-- Upper bound on `affineDiameter E hE` from any nonzero scalar `a` and shift `b`. -/
theorem affineDiameter_le_of_ne_zero {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hE : E.Nonempty) {a : ZMod p} (ha : a ≠ 0) (b : ZMod p) :
    affineDiameter E hE ≤ E.sup' hE fun x ↦ (a * x + b).val := by
  rw [affineDiameter_def]
  have hmem : (a, b) ∈
      (Finset.univ.filter fun a : ZMod p ↦ a ≠ 0) ×ˢ (Finset.univ : Finset (ZMod p)) := by
    simp [ha]
  exact Finset.inf'_le _ hmem

private lemma zmod_val_sub_of_le {p : ℕ} [NeZero p] {u v : ZMod p} (h : v.val ≤ u.val) :
    (u - v).val = u.val - v.val := by
  have hlt : u.val - v.val < p := lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt u)
  have hcast : ((u.val - v.val : ℕ) : ZMod p) = u - v := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [← hcast, ZMod.val_natCast_of_lt hlt]

/-- Difference-form characterization of `affineDiameter`: minimizing over all `(a, b)` with
`a ≠ 0` is equivalent to minimizing `max_{x ∈ E} (a * x - a * x₀).val` over `a ≠ 0` and
`x₀ ∈ E`. -/
theorem affineDiameter_eq_inf_sub {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hE : E.Nonempty) :
    affineDiameter E hE =
      ((Finset.univ.filter fun a : ZMod p ↦ a ≠ 0) ×ˢ E).inf'
        (Finset.Nonempty.product ⟨(1 : ZMod p), by simp⟩ hE)
        fun ax₀ ↦ E.sup' hE fun x ↦ (ax₀.1 * x - ax₀.1 * ax₀.2).val := by
  rw [affineDiameter_def]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun ax₀ hmem ↦ ?_
    rcases Finset.mem_product.mp hmem with ⟨ha, _⟩
    have hmem' : (ax₀.1, -(ax₀.1 * ax₀.2)) ∈
        (Finset.univ.filter fun a : ZMod p ↦ a ≠ 0) ×ˢ (Finset.univ : Finset (ZMod p)) :=
      Finset.mem_product.mpr ⟨ha, Finset.mem_univ _⟩
    refine le_trans (Finset.inf'_le _ hmem') (Finset.sup'_le _ _ fun x hx ↦ ?_)
    rw [← sub_eq_add_neg]
    exact Finset.le_sup' (fun y ↦ (ax₀.1 * y - ax₀.1 * ax₀.2).val) hx
  · refine Finset.le_inf' _ _ ?_
    rintro ⟨a, b⟩ hmem
    rcases Finset.mem_product.mp hmem with ⟨ha, _⟩
    obtain ⟨x₀, hx₀E, hx₀min⟩ := Finset.exists_mem_eq_inf' hE fun x ↦ (a * x + b).val
    have hmem' : (a, x₀) ∈ (Finset.univ.filter fun a : ZMod p ↦ a ≠ 0) ×ˢ E :=
      Finset.mem_product.mpr ⟨ha, hx₀E⟩
    refine le_trans (Finset.inf'_le _ hmem') (Finset.sup'_le _ _ fun x hx ↦ ?_)
    have hle : (a * x₀ + b).val ≤ (a * x + b).val := hx₀min ▸ Finset.inf'_le _ hx
    have hsub : a * x - a * x₀ = (a * x + b) - (a * x₀ + b) := by ring
    rw [hsub, zmod_val_sub_of_le hle]
    exact le_trans (Nat.sub_le _ _) (Finset.le_sup' (fun y ↦ (a * y + b).val) hx)

/-- Existence of an affine shift `(a, b)` with `a ≠ 0` attaining `affineDiameter E hE` and
mapping some element `x₀ ∈ E` to `0`. -/
theorem exists_affineShift_eq_affineDiameter {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hE : E.Nonempty) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∃ b : ZMod p,
      (E.sup' hE fun x ↦ (a * x + b).val) = affineDiameter E hE ∧
      (∀ x ∈ E, (a * x + b).val ≤ affineDiameter E hE) ∧
      ∃ x₀ ∈ E, a * x₀ + b = 0 := by
  have hne : ((Finset.univ.filter fun a : ZMod p ↦ a ≠ 0) ×ˢ E).Nonempty :=
    Finset.Nonempty.product ⟨1, by simp⟩ hE
  obtain ⟨⟨a, x₀⟩, hmem, hmin⟩ :=
    Finset.exists_mem_eq_inf' hne fun ax₀ ↦ E.sup' hE fun x ↦ (ax₀.1 * x - ax₀.1 * ax₀.2).val
  rcases Finset.mem_product.mp hmem with ⟨ha, hx₀⟩
  refine ⟨a, (Finset.mem_filter.mp ha).2, -(a * x₀), ?_, ?_, x₀, hx₀, add_neg_cancel _⟩
  · rw [affineDiameter_eq_inf_sub, hmin]
    refine Finset.sup'_congr hE rfl fun x _ ↦ ?_
    rw [← sub_eq_add_neg]
  · intro x hx
    rw [affineDiameter_eq_inf_sub, hmin, ← sub_eq_add_neg]
    exact Finset.le_sup' (fun y ↦ (a * y - a * x₀).val) hx

/-- Existence of an affine shift `(a, b)` with `a ≠ 0` bounding all coordinates in `a * E + b`
by `affineDiameter E hE` and mapping an element of `E` to `0`. -/
theorem exists_affineShift_le_affineDiameter {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hE : E.Nonempty) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∃ b : ZMod p,
      (∀ x ∈ E, (a * x + b).val ≤ affineDiameter E hE) ∧
      ∃ x₀ ∈ E, a * x₀ + b = 0 := by
  obtain ⟨a, ha, b, _, hle, hx₀⟩ := exists_affineShift_eq_affineDiameter E hE
  exact ⟨a, ha, b, hle, hx₀⟩

/-- Any two distinct elements of `ZMod p` (`p` prime) can be mapped to `0` and `1` by an
invertible affine transformation `x ↦ a * x + b`. -/
theorem exists_affineShift_zero_one_of_ne {p : ℕ} [Fact p.Prime] {x y : ZMod p} (hxy : x ≠ y) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∃ b : ZMod p, a * x + b = 0 ∧ a * y + b = 1 := by
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  refine ⟨(y - x)⁻¹, inv_ne_zero hsub, -((y - x)⁻¹ * x), add_neg_cancel _, ?_⟩
  calc (y - x)⁻¹ * y + -((y - x)⁻¹ * x)
      = (y - x)⁻¹ * (y - x) := by ring
    _ = 1 := inv_mul_cancel₀ hsub

/-- General cardinality lower bound `|E| - 1 ≤ affineDiameter E hE`. -/
theorem card_sub_one_le_affineDiameter {p : ℕ} [Fact p.Prime] (E : Finset (ZMod p))
    (hE : E.Nonempty) :
    E.card - 1 ≤ affineDiameter E hE := by
  obtain ⟨a, ha, b, hle, _⟩ := exists_affineShift_le_affineDiameter E hE
  let f : ZMod p → ℕ := fun x ↦ (a * x + b).val
  have hinj : Function.Injective f := fun x y h ↦
    mul_left_cancel₀ ha (add_right_cancel (ZMod.val_injective p h))
  have hsub : E.image f ⊆ Finset.range (affineDiameter E hE + 1) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hle x hx))
  have hcard : E.card ≤ affineDiameter E hE + 1 := by
    calc E.card = (E.image f).card := (Finset.card_image_of_injective E hinj).symm
      _ ≤ (Finset.range (affineDiameter E hE + 1)).card := Finset.card_le_card hsub
      _ = affineDiameter E hE + 1 := Finset.card_range _
  omega

/-- A singleton set `E` has affine diameter `0`. -/
theorem affineDiameter_eq_zero_of_card_eq_one {p : ℕ} [Fact p.Prime] {E : Finset (ZMod p)}
    (hE : E.Nonempty) (hcard : E.card = 1) :
    affineDiameter E hE = 0 := by
  obtain ⟨x₀, rfl⟩ := Finset.card_eq_one.mp hcard
  have hle := affineDiameter_le_of_ne_zero {x₀} hE (a := 1) one_ne_zero (-x₀)
  rw [Finset.sup'_singleton, one_mul, add_neg_cancel, ZMod.val_zero] at hle
  exact Nat.eq_zero_of_le_zero hle

/-- Every two-element subset `E ⊆ ZMod p` (`p` prime) has affine diameter `1`. -/
theorem affineDiameter_eq_one_of_card_eq_two {p : ℕ} [Fact p.Prime] {E : Finset (ZMod p)}
    (hE : E.Nonempty) (hcard : E.card = 2) :
    affineDiameter E hE = 1 := by
  have hlow : 1 ≤ affineDiameter E hE := by
    have h := card_sub_one_le_affineDiameter E hE
    omega
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨a, ha, b, hx0, hy1⟩ := exists_affineShift_zero_one_of_ne hxy
  have h1p : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  have hup : affineDiameter {x, y} hE ≤ 1 := by
    refine le_trans (affineDiameter_le_of_ne_zero {x, y} hE ha b) ?_
    refine Finset.sup'_le _ _ fun z hz ↦ ?_
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · rw [hx0, ZMod.val_zero]; exact Nat.zero_le 1
    · rw [Finset.mem_singleton.mp hz', hy1, ZMod.val_one]
  exact le_antisymm hup hlow

end AffineDiameter

section DirectListCVPReduction

/-- The Construction-A Euclidean lattice `ℒ(H.checkedBy) ⊆ ℝ^n` associated to parity-check
matrix `H` in the direct `List-CVP` reduction. -/
def directCVPLattice {p m n : ℕ} [Fact p.Prime] (H : Matrix (Fin m) (Fin n) (ZMod p)) :
    Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  codeLattice H.checkedBy

/-- Definitional unfolding of `directCVPLattice`. -/
theorem directCVPLattice_def {p m n : ℕ} [Fact p.Prime] (H : Matrix (Fin m) (Fin n) (ZMod p)) :
    directCVPLattice H = codeLattice H.checkedBy := by rfl

/-- Membership characterization for `directCVPLattice`. -/
@[simp]
theorem mem_directCVPLattice_iff {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ directCVPLattice H ↔
      ∃ z : Fin n → ℤ, H *ᵥ projZMod p z = 0 ∧ v = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := by
  rw [directCVPLattice_def, mem_codeLattice_iff]
  simp only [Matrix.mem_checkedBy_iff]

/-- Discrete topology on `directCVPLattice H`. -/
instance instDiscreteTopologyDirectCVPLattice {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) : DiscreteTopology (directCVPLattice H) := by
  rw [directCVPLattice_def]; infer_instance

/-- Full `ℤ`-lattice structure on `directCVPLattice H`. -/
instance instIsZLatticeDirectCVPLattice {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) : IsZLattice ℝ (directCVPLattice H) :=
  ⟨by
    rw [directCVPLattice_def]
    exact (inferInstance : IsZLattice ℝ (codeLattice H.checkedBy)).span_top⟩

/-- Covolume of `directCVPLattice H` in terms of the dimension of `H.checkedBy`. -/
theorem covolume_directCVPLattice_eq {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) :
    ZLattice.covolume (directCVPLattice H) =
      (p : ℝ) ^ (n - Module.finrank (ZMod p) H.checkedBy) := by
  rw [directCVPLattice_def, covolume_codeLattice]

/-- Covolume `p ^ m` of `directCVPLattice H` when `H` has linearly independent rows. -/
theorem covolume_directCVPLattice_of_linearIndependent {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} (hH : LinearIndependent (ZMod p) H.row) :
    ZLattice.covolume (directCVPLattice H) = (p : ℝ) ^ m := by
  rw [directCVPLattice_def, covolume_codeLattice_checkedBy hH]

/-- Target vector `v = (μ, ..., μ) - ℤ(a) ∈ ℝ^n` for the direct `List-CVP` reduction. -/
noncomputable def directCVPTarget {p n : ℕ} (a : Fin n → ZMod p) (μ : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ μ - ((a i).val : ℝ)

/-- Definitional unfolding of `directCVPTarget`. -/
theorem directCVPTarget_def {p n : ℕ} (a : Fin n → ZMod p) (μ : ℝ) :
    directCVPTarget a μ = WithLp.toLp 2 fun i ↦ μ - ((a i).val : ℝ) := by rfl

/-- Coordinate evaluation of `directCVPTarget`. -/
@[simp]
theorem directCVPTarget_apply {p n : ℕ} (a : Fin n → ZMod p) (μ : ℝ) (i : Fin n) :
    directCVPTarget a μ i = μ - ((a i).val : ℝ) := by rfl

/-- Embedding `φ(e) = ℤ(e) - ℤ(a) ∈ ℝ^n` of a candidate vector `e : Fin n → ZMod p` into
Euclidean space. -/
noncomputable def directCVPEmbed {p n : ℕ} (a : Fin n → ZMod p) (e : Fin n → ZMod p) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ ((e i).val : ℝ) - ((a i).val : ℝ)

/-- Definitional unfolding of `directCVPEmbed`. -/
theorem directCVPEmbed_def {p n : ℕ} (a e : Fin n → ZMod p) :
    directCVPEmbed a e = WithLp.toLp 2 fun i ↦ ((e i).val : ℝ) - ((a i).val : ℝ) := by rfl

/-- Coordinate evaluation of `directCVPEmbed`. -/
@[simp]
theorem directCVPEmbed_apply {p n : ℕ} (a e : Fin n → ZMod p) (i : Fin n) :
    directCVPEmbed a e i = ((e i).val : ℝ) - ((a i).val : ℝ) := by rfl

/-- Recovery map `ψ(y) = 𝔽_p(y) + a` on integer lattice coordinates `y : Fin n → ℤ`. -/
def directCVPRecover {p n : ℕ} (a : Fin n → ZMod p) (y : Fin n → ℤ) : Fin n → ZMod p :=
  fun i ↦ (y i : ZMod p) + a i

/-- Definitional unfolding of `directCVPRecover`. -/
theorem directCVPRecover_def {p n : ℕ} (a : Fin n → ZMod p) (y : Fin n → ℤ) :
    directCVPRecover a y = fun i ↦ (y i : ZMod p) + a i := by rfl

/-- Coordinate evaluation of `directCVPRecover`. -/
@[simp]
theorem directCVPRecover_apply {p n : ℕ} (a : Fin n → ZMod p) (y : Fin n → ℤ) (i : Fin n) :
    directCVPRecover a y i = (y i : ZMod p) + a i := by rfl

/-- Equivalence between `directCVPRecover a y` and `projZMod p (y + liftZMod a)`. -/
theorem directCVPRecover_eq_projZMod_add_liftZMod {p n : ℕ} [NeZero p]
    (a : Fin n → ZMod p) (y : Fin n → ℤ) :
    directCVPRecover a y = projZMod p (y + liftZMod a) := by ext i; simp

/-- Euclidean-vector recovery wrapper extracting integer coordinates via `Int.floor` and
applying `directCVPRecover a`. -/
noncomputable def directCVPRecoverReal {p n : ℕ} (a : Fin n → ZMod p)
    (u : EuclideanSpace ℝ (Fin n)) : Fin n → ZMod p :=
  directCVPRecover a fun i ↦ ⌊u i⌋

/-- Definitional unfolding of `directCVPRecoverReal`. -/
theorem directCVPRecoverReal_def {p n : ℕ} (a : Fin n → ZMod p)
    (u : EuclideanSpace ℝ (Fin n)) :
    directCVPRecoverReal a u = directCVPRecover a fun i ↦ ⌊u i⌋ := by rfl

/-- Coordinate evaluation of `directCVPRecoverReal`. -/
@[simp]
theorem directCVPRecoverReal_apply {p n : ℕ} (a : Fin n → ZMod p)
    (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    directCVPRecoverReal a u i = (⌊u i⌋ : ZMod p) + a i := by rfl

/-- On integer Euclidean vectors `WithLp.toLp 2 (z ·)`, `directCVPRecoverReal` agrees with
`directCVPRecover`. -/
@[simp]
theorem directCVPRecoverReal_toLp_intCast {p n : ℕ} (a : Fin n → ZMod p) (z : Fin n → ℤ) :
    directCVPRecoverReal a (WithLp.toLp 2 fun i ↦ (z i : ℝ)) = directCVPRecover a z := by
  ext i; simp [Int.floor_intCast]

/-- `directCVPEmbed a e` lies in `directCVPLattice H` if and only if `H *ᵥ e = H *ᵥ a`. -/
theorem directCVPEmbed_mem_directCVPLattice_iff {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {a e : Fin n → ZMod p} :
    directCVPEmbed a e ∈ directCVPLattice H ↔ H *ᵥ e = H *ᵥ a := by
  have heq : directCVPEmbed a e =
      WithLp.toLp 2 fun i ↦ ((((e i).val : ℤ) - ((a i).val : ℤ) : ℤ) : ℝ) := by ext i; simp
  have hproj : projZMod p (fun i ↦ ((e i).val : ℤ) - ((a i).val : ℤ)) = e - a := by ext i; simp
  rw [directCVPLattice_def, heq, toLp_intCast_mem_codeLattice_iff, Matrix.mem_checkedBy_iff,
    hproj, Matrix.mulVec_sub, sub_eq_zero]

/-- Any solution `e` with `H *ᵥ e = s` embeds into `directCVPLattice H` whenever `H *ᵥ a = s`. -/
theorem directCVPEmbed_mem_directCVPLattice {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {a e : Fin n → ZMod p}
    (ha : H *ᵥ a = s) (he : H *ᵥ e = s) :
    directCVPEmbed a e ∈ directCVPLattice H :=
  directCVPEmbed_mem_directCVPLattice_iff.mpr (he.trans ha.symm)

/-- Cancellation of `ℤ(a)` in `directCVPEmbed a e - directCVPTarget a μ`. -/
theorem directCVPEmbed_sub_directCVPTarget {p n : ℕ} (a e : Fin n → ZMod p) (μ : ℝ) :
    directCVPEmbed a e - directCVPTarget a μ =
      WithLp.toLp 2 fun i ↦ ((e i).val : ℝ) - μ := by
  ext i; simp [sub_sub_sub_cancel_right]

/-- Exact Euclidean distance between `directCVPEmbed a e` and `directCVPTarget a μ`. -/
theorem norm_directCVPEmbed_sub_directCVPTarget {p n : ℕ} (a e : Fin n → ZMod p) (μ : ℝ) :
    ‖directCVPEmbed a e - directCVPTarget a μ‖ =
      Real.sqrt (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2) := by
  rw [directCVPEmbed_sub_directCVPTarget, EuclideanSpace.norm_eq]
  exact congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs])

/-- Symmetric Euclidean distance `‖directCVPTarget a μ - directCVPEmbed a e‖`. -/
theorem norm_directCVPTarget_sub_directCVPEmbed {p n : ℕ} (a e : Fin n → ZMod p) (μ : ℝ) :
    ‖directCVPTarget a μ - directCVPEmbed a e‖ =
      Real.sqrt (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2) := by
  rw [norm_sub_rev, norm_directCVPEmbed_sub_directCVPTarget]

/-- Integer-coordinate left-inverse identity for `directCVPRecover`. -/
theorem directCVPRecover_sub_val {p n : ℕ} [NeZero p] (a e : Fin n → ZMod p) :
    directCVPRecover a (fun i ↦ ((e i).val : ℤ) - ((a i).val : ℤ)) = e := by ext i; simp

/-- `directCVPRecoverReal a` is a left inverse to `directCVPEmbed a`. -/
@[simp]
theorem directCVPRecoverReal_directCVPEmbed {p n : ℕ} [NeZero p]
    (a e : Fin n → ZMod p) :
    directCVPRecoverReal a (directCVPEmbed a e) = e := by
  have heq : directCVPEmbed a e =
      WithLp.toLp 2 fun i ↦ ((((e i).val : ℤ) - ((a i).val : ℤ) : ℤ) : ℝ) := by ext i; simp
  rw [heq, directCVPRecoverReal_toLp_intCast, directCVPRecover_sub_val]

/-- `Function.LeftInverse` packaging for `directCVPRecoverReal a` and `directCVPEmbed a`. -/
theorem leftInverse_directCVPRecoverReal_directCVPEmbed {p n : ℕ} [NeZero p]
    (a : Fin n → ZMod p) :
    Function.LeftInverse (directCVPRecoverReal a) (directCVPEmbed a) :=
  directCVPRecoverReal_directCVPEmbed a

/-- `directCVPEmbed a` is injective for `p ≠ 0`. -/
theorem directCVPEmbed_injective {p n : ℕ} [NeZero p] (a : Fin n → ZMod p) :
    Function.Injective (directCVPEmbed a) :=
  (leftInverse_directCVPRecoverReal_directCVPEmbed a).injective

/-- Every vector in `directCVPLattice H` recovers via `directCVPRecoverReal a` to a solution of
`H *ᵥ e = s` whenever `H *ᵥ a = s`. -/
theorem mulVec_directCVPRecoverReal_of_mem_directCVPLattice {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {a : Fin n → ZMod p}
    (ha : H *ᵥ a = s) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ directCVPLattice H) :
    H *ᵥ directCVPRecoverReal a u = s := by
  obtain ⟨z, hz, rfl⟩ := mem_directCVPLattice_iff.mp hu
  have hsum : directCVPRecover a z = projZMod p z + a := by ext i; simp
  rw [directCVPRecoverReal_toLp_intCast, hsum, Matrix.mulVec_add, hz, zero_add, ha]

/-- General direct `List-CVP` lattice embedding theorem for any parity-check matrix `H` and
recoverable syndrome `s` (`∃ a, H *ᵥ a = s`). -/
theorem exists_direct_listCVP_embedding_of_exists_mulVec {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) {s : Fin m → ZMod p}
    (hs : ∃ a : Fin n → ZMod p, H *ᵥ a = s) (μ : ℝ) :
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L) (v : EuclideanSpace ℝ (Fin n))
      (φ : (Fin n → ZMod p) → EuclideanSpace ℝ (Fin n))
      (ψ : EuclideanSpace ℝ (Fin n) → (Fin n → ZMod p)),
      L = directCVPLattice H ∧
      ZLattice.covolume L = (p : ℝ) ^ (n - Module.finrank (ZMod p) H.checkedBy) ∧
      Function.LeftInverse ψ φ ∧
      Function.Injective φ ∧
      (∀ e : Fin n → ZMod p, H *ᵥ e = s → φ e ∈ L) ∧
      (∀ u ∈ L, H *ᵥ ψ u = s) ∧
      (∀ e : Fin n → ZMod p,
        ‖φ e - v‖ = Real.sqrt (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)) := by
  obtain ⟨a, ha⟩ := hs
  exact ⟨directCVPLattice H, inferInstance, inferInstance, directCVPTarget a μ,
    directCVPEmbed a, directCVPRecoverReal a, rfl, covolume_directCVPLattice_eq H,
    leftInverse_directCVPRecoverReal_directCVPEmbed a, directCVPEmbed_injective a,
    fun _ he ↦ directCVPEmbed_mem_directCVPLattice ha he,
    fun _ hu ↦ mulVec_directCVPRecoverReal_of_mem_directCVPLattice ha hu,
    fun e ↦ norm_directCVPEmbed_sub_directCVPTarget a e μ⟩

/-- Direct `List-CVP` lattice embedding theorem for a full-row-rank parity-check matrix
`H : Matrix (Fin (n - k)) (Fin n) (ZMod p)` (`k ≤ n`), checking an `[n, k]` code and producing
an `n`-dimensional lattice of covolume `p ^ (n - k)`. -/
theorem exists_direct_listCVP_embedding {p k n : ℕ} [Fact p.Prime] (hk : k ≤ n)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod p)) (hH : LinearIndependent (ZMod p) H.row)
    (s : Fin (n - k) → ZMod p) (μ : ℝ) :
    Module.finrank (ZMod p) H.checkedBy = k ∧
    ∃ (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (_ : DiscreteTopology L)
      (_ : IsZLattice ℝ L) (v : EuclideanSpace ℝ (Fin n))
      (φ : (Fin n → ZMod p) → EuclideanSpace ℝ (Fin n))
      (ψ : EuclideanSpace ℝ (Fin n) → (Fin n → ZMod p)),
      L = directCVPLattice H ∧
      ZLattice.covolume L = (p : ℝ) ^ (n - k) ∧
      Function.LeftInverse ψ φ ∧
      Function.Injective φ ∧
      (∀ e : Fin n → ZMod p, H *ᵥ e = s → φ e ∈ L) ∧
      (∀ u ∈ L, H *ᵥ ψ u = s) ∧
      (∀ e : Fin n → ZMod p,
        ‖φ e - v‖ = Real.sqrt (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)) := by
  have hdim : Module.finrank (ZMod p) H.checkedBy = k :=
    finrank_checkedBy_of_linearIndependent_sub hk hH
  obtain ⟨_, hD, hZ, v, φ, ψ, rfl, hcov, hleft, hinj, hmem, hrec, hnorm⟩ :=
    exists_direct_listCVP_embedding_of_exists_mulVec H
      (exists_mulVec_eq_of_linearIndependent_row hH s) μ
  rw [hdim] at hcov
  exact ⟨hdim, directCVPLattice H, hD, hZ, v, φ, ψ, rfl, hcov, hleft, hinj, hmem, hrec, hnorm⟩

private lemma uniformOfFinset_real_congr_on {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) {A B : Set α}
    (h : ∀ x ∈ S, x ∈ A ↔ x ∈ B) :
    (MeasureTheory.Measure.uniformOfFinset S).real A =
      (MeasureTheory.Measure.uniformOfFinset S).real B := by
  classical
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.uniformOfFinset_apply, MeasureTheory.Measure.uniformOfFinset_apply]
  have hcard : (S.filter (· ∈ A)).card = (S.filter (· ∈ B)).card := by
    congr 1; ext x; simp only [Finset.mem_filter]; exact and_congr_right (h x)
  rw [hcard]

private lemma uniformOfFinset_real_mono_on {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) {A B : Set α}
    (h : ∀ x ∈ S, x ∈ A → x ∈ B) :
    (MeasureTheory.Measure.uniformOfFinset S).real A ≤
      (MeasureTheory.Measure.uniformOfFinset S).real B := by
  classical
  rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.uniformOfFinset_apply, MeasureTheory.Measure.uniformOfFinset_apply]
  by_cases hS : S.Nonempty
  · have hne : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
    refine ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hne) ?_
    refine ENNReal.div_le_div_right (Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)) _
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h x hx.1 hx.2⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]; simp

private lemma uniformOfFinset_real_eq_one_of_forall {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Finset α} (hS : S.Nonempty) {A : Set α}
    (h : ∀ x ∈ S, x ∈ A) :
    (MeasureTheory.Measure.uniformOfFinset S).real A = 1 := by
  classical
  rw [MeasureTheory.measureReal_def, MeasureTheory.Measure.uniformOfFinset_apply]
  have hfilt : S.filter (· ∈ A) = S := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]; exact h x
  rw [hfilt, ENNReal.div_self (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS))
    (ENNReal.natCast_ne_top _), ENNReal.toReal_one]

/-- Equivalence of `errorBallProb E n μ R` with the uniform probability over the lifted integer
product `(ℤ(E))^n`. -/
theorem errorBallProb_eq_uniformOfFinset_image_int {p : ℕ} [NeZero p]
    (E : Finset (ZMod p)) (n : ℕ) (μ R : ℝ) :
    errorBallProb E n μ R =
      (MeasureTheory.Measure.uniformOfFinset
        (Fintype.piFinset fun _ : Fin n ↦ E.image fun x : ZMod p ↦ (x.val : ℤ))).real
        {z : Fin n → ℤ | ∑ i : Fin n, ((z i : ℝ) - μ) ^ 2 ≤ R ^ 2} := by
  rw [errorBallProb_def]
  let S₁ := Fintype.piFinset fun _ : Fin n ↦ E
  let S₂ := Fintype.piFinset fun _ : Fin n ↦ E.image fun x : ZMod p ↦ (x.val : ℤ)
  have hbij : Set.BijOn (liftZMod (p := p) (ι := Fin n)) (S₁ : Set (Fin n → ZMod p))
      (S₂ : Set (Fin n → ℤ)) := by
    refine ⟨fun e he ↦ ?_, fun e₁ _ e₂ _ h ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [S₁, S₂, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_image] at he ⊢
      exact fun i ↦ ⟨e i, he i, by simp⟩
    · ext i
      have hi := congrFun h i
      simp only [liftZMod_apply] at hi
      exact ZMod.val_injective p (Int.ofNat.inj hi)
    · simp only [S₂, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_image] at hz
      choose e he hze using hz
      refine ⟨e, Finset.mem_coe.mpr (Fintype.mem_piFinset.mpr he), funext fun i ↦ ?_⟩
      simpa [liftZMod_apply] using hze i
  have hmap : (MeasureTheory.Measure.uniformOfFinset S₁).map liftZMod =
      MeasureTheory.Measure.uniformOfFinset S₂ := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      ← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact hbij.map_uniformOn
  have hae : AEMeasurable (liftZMod (p := p) (ι := Fin n))
      (MeasureTheory.Measure.uniformOfFinset S₁) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact Finset.aemeasurable_uniformOn_finset _ _
  let T : Set (Fin n → ℤ) := {z : Fin n → ℤ | ∑ i : Fin n, ((z i : ℝ) - μ) ^ 2 ≤ R ^ 2}
  have hpre : liftZMod ⁻¹' T =
      {e : Fin n → ZMod p | ∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2 ≤ R ^ 2} := by ext e; simp [T]
  rw [← hmap, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.map_apply_of_aemeasurable hae MeasurableSet.of_discrete, hpre]

/-- Finite candidate filter extracting `E`-restricted vectors from a finite `List-CVP` output
set via `directCVPRecoverReal a`. -/
noncomputable def directCVPFilterList {p n : ℕ} (E : Finset (ZMod p))
    (a : Fin n → ZMod p) (candidates : Finset (EuclideanSpace ℝ (Fin n))) :
    Finset (Fin n → ZMod p) :=
  (candidates.image (directCVPRecoverReal a)).filter fun e ↦ ∀ i, e i ∈ E

/-- Definitional unfolding of `directCVPFilterList`. -/
theorem directCVPFilterList_def {p n : ℕ} (E : Finset (ZMod p)) (a : Fin n → ZMod p)
    (candidates : Finset (EuclideanSpace ℝ (Fin n))) :
    directCVPFilterList E a candidates =
      (candidates.image (directCVPRecoverReal a)).filter fun e ↦ ∀ i, e i ∈ E := by rfl

/-- Membership characterization of `directCVPFilterList`. -/
@[simp]
theorem mem_directCVPFilterList_iff {p n : ℕ} {E : Finset (ZMod p)} {a : Fin n → ZMod p}
    {candidates : Finset (EuclideanSpace ℝ (Fin n))} {e : Fin n → ZMod p} :
    e ∈ directCVPFilterList E a candidates ↔
      (∃ u ∈ candidates, directCVPRecoverReal a u = e) ∧ ∀ i, e i ∈ E := by
  simp [directCVPFilterList_def]

/-- Cardinality of `directCVPFilterList` is at most the size of the `List-CVP` output list. -/
theorem card_directCVPFilterList_le {p n : ℕ} (E : Finset (ZMod p)) (a : Fin n → ZMod p)
    (candidates : Finset (EuclideanSpace ℝ (Fin n))) :
    (directCVPFilterList E a candidates).card ≤ candidates.card := by
  rw [directCVPFilterList_def]
  exact le_trans (Finset.card_filter_le _ _) Finset.card_image_le

/-- Exact characterization of when `directCVPEmbed a e` belongs to `listCVPSolutions` for
`0 ≤ R` and `H *ᵥ a = s`. -/
theorem directCVPEmbed_mem_listCVPSolutions_iff {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {a e : Fin n → ZMod p}
    (ha : H *ᵥ a = s) (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    directCVPEmbed a e ∈
        listCVPSolutions (directCVPLattice H) (directCVPTarget a μ) R ↔
      H *ᵥ e = s ∧ ∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2 ≤ R ^ 2 := by
  rw [mem_listCVPSolutions_iff, directCVPEmbed_mem_directCVPLattice_iff, ha,
    norm_directCVPTarget_sub_directCVPEmbed, Real.sqrt_le_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hR, h⟩⟩

/-- Any `ResSD` solution within squared Euclidean distance `R ^ 2` of `μ` (`0 ≤ R`) embeds into
`listCVPSolutions (directCVPLattice H) (directCVPTarget a μ) R`. -/
theorem directCVPEmbed_mem_listCVPSolutions_of_resSD {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {E : Set (ZMod p)}
    {a e : Fin n → ZMod p} (ha : H *ᵥ a = s) (he : e ∈ resSDSolutions H s E)
    (μ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2 ≤ R ^ 2) :
    directCVPEmbed a e ∈
      listCVPSolutions (directCVPLattice H) (directCVPTarget a μ) R :=
  (directCVPEmbed_mem_listCVPSolutions_iff ha μ hR).mpr
    ⟨(mem_resSDSolutions_iff.mp he).2, hdist⟩

/-- Soundness of `directCVPFilterList`: every vector recovered from a subset of
`directCVPLattice H` (in particular from `listCVPSolutions`) is a valid `ResSD` solution. -/
theorem directCVPFilterList_subset_resSDSolutions {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} (E : Finset (ZMod p))
    {a : Fin n → ZMod p} (ha : H *ᵥ a = s)
    {candidates : Finset (EuclideanSpace ℝ (Fin n))}
    (hcand : ∀ u ∈ candidates, u ∈ directCVPLattice H) :
    (directCVPFilterList E a candidates : Set (Fin n → ZMod p)) ⊆
      resSDSolutions H s (E : Set (ZMod p)) := by
  intro e he
  rcases mem_directCVPFilterList_iff.mp (Finset.mem_coe.mp he) with ⟨⟨u, huc, rfl⟩, heE⟩
  exact mem_resSDSolutions_iff.mpr
    ⟨heE, mulVec_directCVPRecoverReal_of_mem_directCVPLattice ha (hcand u huc)⟩

/-- Deterministic completeness of `directCVPFilterList` on the full finite `List-CVP` output
finset: every `ResSD` solution within squared distance `R ^ 2` (`0 ≤ R`) is recovered, and
every recovered vector belongs to `resSDSolutions H s E`. -/
theorem mem_directCVPFilterList_of_resSD {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} (E : Finset (ZMod p))
    {a e : Fin n → ZMod p} (ha : H *ᵥ a = s)
    (he : e ∈ resSDSolutions H s (E : Set (ZMod p))) (μ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hdist : ∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2 ≤ R ^ 2) :
    e ∈ directCVPFilterList E a
        (finite_listCVPSolutions (directCVPLattice H) (directCVPTarget a μ) R).toFinset ∧
      (directCVPFilterList E a
          (finite_listCVPSolutions (directCVPLattice H) (directCVPTarget a μ) R).toFinset :
          Set (Fin n → ZMod p)) ⊆
        resSDSolutions H s (E : Set (ZMod p)) := by
  refine ⟨mem_directCVPFilterList_iff.mpr
      ⟨⟨directCVPEmbed a e, (Set.Finite.mem_toFinset _).mpr
        (directCVPEmbed_mem_listCVPSolutions_of_resSD ha he μ hR hdist),
        directCVPRecoverReal_directCVPEmbed a e⟩, (mem_resSDSolutions_iff.mp he).1⟩,
    directCVPFilterList_subset_resSDSolutions E ha fun _ hu ↦
      (mem_listCVPSolutions_iff.mp ((Set.Finite.mem_toFinset _).mp hu)).1⟩

/-- Canonical syndrome-solution selector depending only on `(H, s)`. -/
noncomputable def anySyndromeSol {p m n : ℕ} [NeZero p] (H : Matrix (Fin m) (Fin n) (ZMod p))
    (s : Fin m → ZMod p) : Fin n → ZMod p :=
  if h : ∃ a : Fin n → ZMod p, H *ᵥ a = s then h.choose else 0

/-- Definitional unfolding of `anySyndromeSol`. -/
theorem anySyndromeSol_def {p m n : ℕ} [NeZero p] (H : Matrix (Fin m) (Fin n) (ZMod p))
    (s : Fin m → ZMod p) :
    anySyndromeSol H s =
      if h : ∃ a : Fin n → ZMod p, H *ᵥ a = s then h.choose else 0 := by rfl

/-- `anySyndromeSol H s` satisfies `H *ᵥ anySyndromeSol H s = s` whenever `s` is in the column
span of `H`. -/
theorem mulVec_anySyndromeSol_of_exists {p m n : ℕ} [NeZero p]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) {s : Fin m → ZMod p}
    (hs : ∃ a : Fin n → ZMod p, H *ᵥ a = s) :
    H *ᵥ anySyndromeSol H s = s := by
  rw [anySyndromeSol_def, dite_eq_left hs]
  exact hs.choose_spec

/-- For any `e`, `anySyndromeSol H (H *ᵥ e)` solves the linear system `H *ᵥ a = H *ᵥ e`. -/
@[simp]
theorem mulVec_anySyndromeSol_mulVec {p m n : ℕ} [NeZero p]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (e : Fin n → ZMod p) :
    H *ᵥ anySyndromeSol H (H *ᵥ e) = H *ᵥ e :=
  mulVec_anySyndromeSol_of_exists H ⟨e, rfl⟩

/-- Planted uniform-solution success probability: over uniform `e ∼ E^n`, the probability that
`directCVPEmbed (anySyndromeSol H (H *ᵥ e)) e` lies in the `List-CVP` ball of radius `R`
(`0 ≤ R`) equals `errorBallProb E n μ R`. -/
theorem planted_listCVP_prob_eq_errorBallProb {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (E : Finset (ZMod p))
    (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)).real
      {e : Fin n → ZMod p |
        directCVPEmbed (anySyndromeSol H (H *ᵥ e)) e ∈
          listCVPSolutions (directCVPLattice H)
            (directCVPTarget (anySyndromeSol H (H *ᵥ e)) μ) R} =
      errorBallProb E n μ R := by
  rw [errorBallProb_def]
  refine uniformOfFinset_real_congr_on _ fun e _ ↦ ?_
  simp only [Set.mem_ofPred]
  rw [directCVPEmbed_mem_listCVPSolutions_iff (mulVec_anySyndromeSol_mulVec H e) μ hR]
  simp

/-- Over uniform `e ∼ E^n`, the probability that `directCVPFilterList` on the `List-CVP` output
recovers a valid `ResSD` solution for `(H, H *ᵥ e)` is at least `errorBallProb E n μ R`. -/
theorem planted_directCVPFilterList_prob_ge_errorBallProb {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (E : Finset (ZMod p))
    (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    errorBallProb E n μ R ≤
      (MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)).real
        {e : Fin n → ZMod p |
          ∃ e' ∈ directCVPFilterList E (anySyndromeSol H (H *ᵥ e))
            (finite_listCVPSolutions (directCVPLattice H)
              (directCVPTarget (anySyndromeSol H (H *ᵥ e)) μ) R).toFinset,
            e' ∈ resSDSolutions H (H *ᵥ e) (E : Set (ZMod p))} := by
  rw [errorBallProb_def]
  refine uniformOfFinset_real_mono_on _ fun e heS hdist ↦ ?_
  have he_res : e ∈ resSDSolutions H (H *ᵥ e) (E : Set (ZMod p)) :=
    mem_resSDSolutions_iff.mpr ⟨Fintype.mem_piFinset.mp heS, rfl⟩
  exact ⟨e, (mem_directCVPFilterList_of_resSD E (mulVec_anySyndromeSol_mulVec H e)
    he_res μ hR hdist).1, he_res⟩

/-- Exact hit probability `errorBallProb (rootPowers ω z) n μ R` under multiplicative
randomization `c ∼ (rootPowers ω z)^n` that the randomized secret `i ↦ e₀ i * c i` lands in
the `List-CVP` ball of `(multRandH H c, s)`. -/
theorem multRand_listCVP_prob_eq_errorBallProb {p m n z : ℕ} [Fact p.Prime] {ω : ZMod p}
    (hω : IsPrimitiveRoot ω z) (hz : 0 < z) {H : Matrix (Fin m) (Fin n) (ZMod p)}
    {s : Fin m → ZMod p} {e₀ : Fin n → ZMod p}
    (he₀ : e₀ ∈ resSDSolutions H s (rootPowers ω z : Set (ZMod p)))
    (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (MeasureTheory.Measure.uniformOfFinset
      (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)).real
      {c : Fin n → ZMod p |
        directCVPEmbed (anySyndromeSol (multRandH H c) s) (fun i ↦ e₀ i * c i) ∈
          listCVPSolutions (directCVPLattice (multRandH H c))
            (directCVPTarget (anySyndromeSol (multRandH H c) s) μ) R} =
      errorBallProb (rootPowers ω z) n μ R := by
  let S := Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z
  let g : (Fin n → ZMod p) → (Fin n → ZMod p) := fun c i ↦ e₀ i * c i
  let B : Set (Fin n → ZMod p) :=
    {x : Fin n → ZMod p | ∑ i : Fin n, (((x i).val : ℝ) - μ) ^ 2 ≤ R ^ 2}
  have hae : AEMeasurable g (MeasureTheory.Measure.uniformOfFinset S) := by
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset]
    exact Finset.aemeasurable_uniformOn_finset _ _
  have hprobB : (MeasureTheory.Measure.uniformOfFinset S).real (g ⁻¹' B) =
      errorBallProb (rootPowers ω z) n μ R := by
    calc (MeasureTheory.Measure.uniformOfFinset S).real (g ⁻¹' B)
        = ((MeasureTheory.Measure.uniformOfFinset S).map g).real B := by
          rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
            MeasureTheory.Measure.map_apply_of_aemeasurable hae MeasurableSet.of_discrete]
      _ = errorBallProb (rootPowers ω z) n μ R := by
          rw [map_uniformOfFinset_mul_eq hω hz he₀, errorBallProb_def]
  rw [← hprobB]
  refine uniformOfFinset_real_congr_on S fun c hcS ↦ ?_
  have hc : ∀ i, c i ∈ rootPowers ω z := Fintype.mem_piFinset.mp hcS
  have he' := (mem_resSDSolutions_multRand_iff hω hz hc).mpr he₀
  have hmul := (mem_resSDSolutions_iff.mp he').2
  have ha := mulVec_anySyndromeSol_of_exists (multRandH H c) ⟨fun i ↦ e₀ i * c i, hmul⟩
  simp only [Set.mem_ofPred, Set.mem_preimage, B, g]
  rw [directCVPEmbed_mem_listCVPSolutions_iff ha μ hR]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hmul, h⟩⟩

/-- Multiplicative randomization recovery for `List-CVP`: when `E = rootPowers ω z` and a
solution `e₀ ∈ resSDSolutions H s E` exists, with probability at least
`errorBallProb (rootPowers ω z) n μ R` over uniform `c ∼ E^n`, converting the `List-CVP`
filtered list on `(multRandH H c, s)` via `x' ↦ (fun i ↦ x' i * (c i)⁻¹)` yields a nonempty
set of valid solutions in `resSDSolutions H s E` (containing `e₀`). -/
theorem multRand_listCVP_recover_prob_ge_errorBallProb {p m n z : ℕ} [Fact p.Prime]
    {ω : ZMod p} (hω : IsPrimitiveRoot ω z) (hz : 0 < z)
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {e₀ : Fin n → ZMod p}
    (he₀ : e₀ ∈ resSDSolutions H s (rootPowers ω z : Set (ZMod p)))
    (μ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    errorBallProb (rootPowers ω z) n μ R ≤
      (MeasureTheory.Measure.uniformOfFinset
        (Fintype.piFinset fun _ : Fin n ↦ rootPowers ω z)).real
        {c : Fin n → ZMod p |
          let Lc := directCVPFilterList (rootPowers ω z)
            (anySyndromeSol (multRandH H c) s)
            (finite_listCVPSolutions (directCVPLattice (multRandH H c))
              (directCVPTarget (anySyndromeSol (multRandH H c) s) μ) R).toFinset
          let out := Lc.image fun x' i ↦ x' i * (c i)⁻¹
          e₀ ∈ out ∧ (out : Set (Fin n → ZMod p)) ⊆
            resSDSolutions H s (rootPowers ω z : Set (ZMod p))} := by
  rw [← multRand_listCVP_prob_eq_errorBallProb hω hz he₀ μ hR]
  refine uniformOfFinset_real_mono_on _ fun c hcS hmem_cvp ↦ ?_
  have hc : ∀ i, c i ∈ rootPowers ω z := Fintype.mem_piFinset.mp hcS
  have he' := (mem_resSDSolutions_multRand_iff hω hz hc).mpr he₀
  have hmul := (mem_resSDSolutions_iff.mp he').2
  have ha := mulVec_anySyndromeSol_of_exists (multRandH H c) ⟨fun i ↦ e₀ i * c i, hmul⟩
  have hdist := ((directCVPEmbed_mem_listCVPSolutions_iff ha μ hR).mp hmem_cvp).2
  have hrec := mem_directCVPFilterList_of_resSD (rootPowers ω z) ha he' μ hR hdist
  refine ⟨Finset.mem_image.mpr ⟨fun i ↦ e₀ i * c i, hrec.1, funext fun i ↦ ?_⟩, fun y hy ↦ ?_⟩
  · rw [mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_rootPowers hω hz (hc i)), mul_one]
  · rcases Finset.mem_image.mp hy with ⟨x', hx', rfl⟩
    exact multTrunc_recover hω hz le_rfl hc (hrec.2 hx')

end DirectListCVPReduction

section AffineDiameterReduction

/-- Under an affine shift `(a, b)` bounding all coordinates in `affineShiftE E a b` by
`affineDiameter E hE`, every shifted error vector `e' ∈ (affineShiftE E a b)^n` has squared
Euclidean distance at most `(√n * D_E / 2)^2` from `D_E / 2`. -/
theorem sq_dist_le_of_mem_affineShiftE {p n : ℕ} [Fact p.Prime] {E : Finset (ZMod p)}
    (hE : E.Nonempty) {a b : ZMod p}
    (hb : ∀ x ∈ E, (a * x + b).val ≤ affineDiameter E hE)
    {e' : Fin n → ZMod p} (he' : ∀ i, e' i ∈ affineShiftE E a b) :
    ∑ i : Fin n, (((e' i).val : ℝ) - (affineDiameter E hE : ℝ) / 2) ^ 2 ≤
      (Real.sqrt n * (affineDiameter E hE : ℝ) / 2) ^ 2 := by
  let D : ℝ := (affineDiameter E hE : ℝ)
  have hterm : ∀ i : Fin n, (((e' i).val : ℝ) - D / 2) ^ 2 ≤ (D / 2) ^ 2 := fun i ↦ by
    obtain ⟨x, hx, hxe⟩ := mem_affineShiftE_iff.mp (he' i)
    have h0 : (0 : ℝ) ≤ ((e' i).val : ℝ) := Nat.cast_nonneg _
    have hle : ((e' i).val : ℝ) ≤ D := hxe ▸ Nat.cast_le.mpr (hb x hx)
    exact sq_le_sq' (by linarith) (by linarith)
  calc ∑ i : Fin n, (((e' i).val : ℝ) - D / 2) ^ 2
      ≤ ∑ _ : Fin n, (D / 2) ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) * (D / 2) ^ 2 := by simp
    _ = Real.sqrt n ^ 2 * (D / 2) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    _ = (Real.sqrt n * D / 2) ^ 2 := by ring

/-- Exact success probability `errorBallProb = 1` for the affine-diameter center `D_E / 2` and
radius `√n * D_E / 2`. -/
theorem errorBallProb_affineShiftE_eq_one {p : ℕ} [Fact p.Prime] {E : Finset (ZMod p)}
    (hE : E.Nonempty) (n : ℕ) {a b : ZMod p}
    (hb : ∀ x ∈ E, (a * x + b).val ≤ affineDiameter E hE) :
    errorBallProb (affineShiftE E a b) n ((affineDiameter E hE : ℝ) / 2)
      (Real.sqrt n * (affineDiameter E hE : ℝ) / 2) = 1 := by
  rw [errorBallProb_def]
  have ⟨x₀, hx₀⟩ := hE
  refine uniformOfFinset_real_eq_one_of_forall
    ⟨fun _ ↦ a * x₀ + b, Fintype.mem_piFinset.mpr fun _ ↦ mem_affineShiftE_iff.mpr ⟨x₀, hx₀, rfl⟩⟩
    fun e' he'S ↦ sq_dist_le_of_mem_affineShiftE hE hb (Fintype.mem_piFinset.mp he'S)

/-- Nonzero affine scaling `affineShiftH H a` preserves the checked code `H.checkedBy`. -/
theorem checkedBy_affineShiftH {F : Type*} [Field F] {m n : ℕ}
    (H : Matrix (Fin m) (Fin n) F) {a : F} (ha : a ≠ 0) :
    (affineShiftH H a).checkedBy = H.checkedBy := by
  ext x
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff, affineShiftH_def, Matrix.smul_mulVec,
    smul_eq_zero_iff_right (inv_ne_zero ha)]

/-- Nonzero affine scaling `affineShiftH H a` preserves `directCVPLattice`. -/
theorem directCVPLattice_affineShiftH {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) {a : ZMod p} (ha : a ≠ 0) :
    directCVPLattice (affineShiftH H a) = directCVPLattice H := by
  rw [directCVPLattice_def, directCVPLattice_def, checkedBy_affineShiftH H ha]

/-- Finite recovery set mapping the `List-CVP` output on `(affineShiftH H a, affineShiftS ...)`
back to solutions of `(H, s, E)` via `e' ↦ (fun i ↦ a⁻¹ * (e' i - b))`. -/
noncomputable def affineDiameterRecoverFinset {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (E : Finset (ZMod p))
    (a b : ZMod p) (a₀ : Fin n → ZMod p) (μ R : ℝ) : Finset (Fin n → ZMod p) :=
  (directCVPFilterList (affineShiftE E a b) a₀
    (finite_listCVPSolutions (directCVPLattice (affineShiftH H a))
      (directCVPTarget a₀ μ) R).toFinset).image fun e' i ↦ a⁻¹ * (e' i - b)

/-- Definitional unfolding of `affineDiameterRecoverFinset`. -/
theorem affineDiameterRecoverFinset_def {p m n : ℕ} [Fact p.Prime]
    (H : Matrix (Fin m) (Fin n) (ZMod p)) (E : Finset (ZMod p))
    (a b : ZMod p) (a₀ : Fin n → ZMod p) (μ R : ℝ) :
    affineDiameterRecoverFinset H E a b a₀ μ R =
      (directCVPFilterList (affineShiftE E a b) a₀
        (finite_listCVPSolutions (directCVPLattice (affineShiftH H a))
          (directCVPTarget a₀ μ) R).toFinset).image fun e' i ↦ a⁻¹ * (e' i - b) := by rfl

/-- Deterministically (`ρ = 1`), every `e : resSDSolutions H s E` maps via `affineShiftEquiv`
and `directCVPEmbed` into `listCVPSolutions` at radius `√n * D_E / 2`. -/
theorem directCVPEmbed_affineShiftEquiv_mem_listCVPSolutions {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {E : Finset (ZMod p)}
    (hE : E.Nonempty) {a b : ZMod p} (ha : a ≠ 0)
    (hb : ∀ x ∈ E, (a * x + b).val ≤ affineDiameter E hE) {a₀ : Fin n → ZMod p}
    (ha₀ : affineShiftH H a *ᵥ a₀ = affineShiftS H s a b)
    (e : resSDSolutions H s (E : Set (ZMod p))) :
    directCVPEmbed a₀ (affineShiftEquiv H s (E : Set (ZMod p)) ha b e : Fin n → ZMod p) ∈
      listCVPSolutions (directCVPLattice (affineShiftH H a))
        (directCVPTarget a₀ ((affineDiameter E hE : ℝ) / 2))
        (Real.sqrt n * (affineDiameter E hE : ℝ) / 2) := by
  let e' : Fin n → ZMod p := affineShiftEquiv H s (E : Set (ZMod p)) ha b e
  have he' : e' ∈ resSDSolutions (affineShiftH H a) (affineShiftS H s a b)
      (affineShiftE E a b : Set (ZMod p)) := by
    rw [coe_affineShiftE]
    exact (affineShiftEquiv H s (E : Set (ZMod p)) ha b e).property
  exact directCVPEmbed_mem_listCVPSolutions_of_resSD ha₀ he' _ (by positivity)
    (sq_dist_le_of_mem_affineShiftE hE hb (mem_resSDSolutions_iff.mp he').1)

/-- Exact equality between `affineDiameterRecoverFinset` at `(D_E / 2, √n * D_E / 2)` and the
full `ResSD` solution set `resSDSolutions H s E`. -/
theorem coe_affineDiameterRecoverFinset_eq_resSDSolutions {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p} {E : Finset (ZMod p)}
    (hE : E.Nonempty) {a b : ZMod p} (ha : a ≠ 0)
    (hb : ∀ x ∈ E, (a * x + b).val ≤ affineDiameter E hE) {a₀ : Fin n → ZMod p}
    (ha₀ : affineShiftH H a *ᵥ a₀ = affineShiftS H s a b) :
    (affineDiameterRecoverFinset H E a b a₀ ((affineDiameter E hE : ℝ) / 2)
        (Real.sqrt n * (affineDiameter E hE : ℝ) / 2) : Set (Fin n → ZMod p)) =
      resSDSolutions H s (E : Set (ZMod p)) := by
  have hR : 0 ≤ Real.sqrt n * (affineDiameter E hE : ℝ) / 2 := by positivity
  ext e
  simp only [Finset.mem_coe, affineDiameterRecoverFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    have hsub := directCVPFilterList_subset_resSDSolutions (affineShiftE E a b) ha₀
      (candidates := (finite_listCVPSolutions (directCVPLattice (affineShiftH H a))
        (directCVPTarget a₀ ((affineDiameter E hE : ℝ) / 2))
        (Real.sqrt n * (affineDiameter E hE : ℝ) / 2)).toFinset)
      fun _ hu ↦ (mem_listCVPSolutions_iff.mp ((Set.Finite.mem_toFinset _).mp hu)).1
    have he'_res : e' ∈ resSDSolutions (affineShiftH H a) (affineShiftS H s a b)
        ((fun x ↦ a * x + b) '' (E : Set (ZMod p))) := by
      rw [← coe_affineShiftE]; exact hsub he'
    exact (mem_resSDSolutions_affineShift_inv_iff ha b).mpr he'_res
  · intro he
    let e' : Fin n → ZMod p := fun i ↦ a * e i + b
    have he'_res : e' ∈ resSDSolutions (affineShiftH H a) (affineShiftS H s a b)
        (affineShiftE E a b : Set (ZMod p)) := by
      rw [coe_affineShiftE]; exact (mem_resSDSolutions_affineShift_iff ha b).mpr he
    have hmem := (mem_directCVPFilterList_of_resSD (affineShiftE E a b) ha₀ he'_res
      ((affineDiameter E hE : ℝ) / 2) hR
      (sq_dist_le_of_mem_affineShiftE hE hb (mem_resSDSolutions_iff.mp he'_res).1)).1
    exact ⟨e', hmem, funext fun i ↦ by simp [e', ← mul_assoc, inv_mul_cancel₀ ha]⟩

/-- Complete deterministic affine-diameter reduction of `ResSD` on full-row-rank
`H : Matrix (Fin (n - k)) (Fin n) (ZMod p)` (`k ≤ n`) checking an `[n, k]` code to `List-CVP`
over an `n`-dimensional lattice of covolume `p ^ (n - k)` at radius `√n * D_E / 2` with
success probability `1`. -/
theorem affineDiameter_listCVP_reduction {p k n : ℕ} [Fact p.Prime] (hk : k ≤ n)
    (H : Matrix (Fin (n - k)) (Fin n) (ZMod p)) (hH : LinearIndependent (ZMod p) H.row)
    (s : Fin (n - k) → ZMod p) {E : Finset (ZMod p)} (hE : E.Nonempty) :
    Module.finrank (ZMod p) H.checkedBy = k ∧
    ∃ (a b : ZMod p) (ha : a ≠ 0) (a₀ : Fin n → ZMod p),
      (∀ x ∈ E, (a * x + b).val ≤ affineDiameter E hE) ∧
      affineShiftH H a *ᵥ a₀ = affineShiftS H s a b ∧
      directCVPLattice (affineShiftH H a) = directCVPLattice H ∧
      ZLattice.covolume (directCVPLattice (affineShiftH H a)) = (p : ℝ) ^ (n - k) ∧
      errorBallProb (affineShiftE E a b) n ((affineDiameter E hE : ℝ) / 2)
        (Real.sqrt n * (affineDiameter E hE : ℝ) / 2) = 1 ∧
      (∀ e : resSDSolutions H s (E : Set (ZMod p)),
        directCVPEmbed a₀ (affineShiftEquiv H s (E : Set (ZMod p)) ha b e : Fin n → ZMod p) ∈
          listCVPSolutions (directCVPLattice (affineShiftH H a))
            (directCVPTarget a₀ ((affineDiameter E hE : ℝ) / 2))
            (Real.sqrt n * (affineDiameter E hE : ℝ) / 2)) ∧
      (affineDiameterRecoverFinset H E a b a₀ ((affineDiameter E hE : ℝ) / 2)
          (Real.sqrt n * (affineDiameter E hE : ℝ) / 2) : Set (Fin n → ZMod p)) =
        resSDSolutions H s (E : Set (ZMod p)) := by
  have hdim : Module.finrank (ZMod p) H.checkedBy = k :=
    finrank_checkedBy_of_linearIndependent_sub hk hH
  obtain ⟨a, ha, b, hb, _⟩ := exists_affineShift_le_affineDiameter E hE
  have hH' : LinearIndependent (ZMod p) (affineShiftH H a).row := by
    have hrow : (affineShiftH H a).row =
        fun i : Fin (n - k) ↦ (Units.mk0 a⁻¹ (inv_ne_zero ha) : ZMod p) • H.row i := by
      ext i j; simp [Matrix.row_apply, smul_eq_mul]
    rw [hrow]
    exact hH.units_smul fun _ ↦ Units.mk0 a⁻¹ (inv_ne_zero ha)
  obtain ⟨a₀, ha₀⟩ := exists_mulVec_eq_of_linearIndependent_row hH' (affineShiftS H s a b)
  refine ⟨hdim, a, b, ha, a₀, hb, ha₀, directCVPLattice_affineShiftH H ha, ?_,
    errorBallProb_affineShiftE_eq_one hE n hb,
    directCVPEmbed_affineShiftEquiv_mem_listCVPSolutions hE ha hb ha₀,
    coe_affineDiameterRecoverFinset_eq_resSDSolutions hE ha hb ha₀⟩
  rw [directCVPLattice_affineShiftH H ha, covolume_directCVPLattice_eq, hdim]

/-- For `1 ≤ n`, the shortest nonzero vector norm of `directCVPLattice H` is strictly positive. -/
theorem shortestLatticeVectorNorm_directCVPLattice_pos {p m n : ℕ} [Fact p.Prime]
    (hn : 1 ≤ n) (H : Matrix (Fin m) (Fin n) (ZMod p)) :
    0 < shortestLatticeVectorNorm (directCVPLattice H) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i₀ (p : ℝ))
  have hwL : w ∈ directCVPLattice H := by
    rw [mem_directCVPLattice_iff]
    refine ⟨Pi.single i₀ (p : ℤ), ?_, ?_⟩
    · have hz0 : projZMod p (Pi.single i₀ (p : ℤ)) = 0 := by
        ext j
        rw [projZMod_apply, Pi.zero_apply]
        by_cases hj : j = i₀ <;> simp [hj]
      rw [hz0, Matrix.mulVec_zero]
    · ext j
      by_cases hj : j = i₀ <;> simp [w, hj]
  have hw0 : w ≠ 0 := by
    intro h0
    have hp0 : (p : ℝ) = 0 := by
      simpa [w] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v.ofLp i₀) h0
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hp0
  exact (nonempty_svpSolutions_of_exists_ne_zero (directCVPLattice H) ⟨w, hwL, hw0⟩).2

/-- Pure-`CVP` unique-closest-vector degeneration (`rem:pure-cvp`, `main.tex:1001-1004, 1031`):
if `H *ᵥ a = s`, `H *ᵥ e = s`, and `‖directCVPTarget a μ - directCVPEmbed a e‖` is strictly less
than half the shortest nonzero vector norm of `directCVPLattice H`, then
`cvpSolutions (directCVPLattice H) (directCVPTarget a μ) = {directCVPEmbed a e}`. -/
theorem cvpSolutions_eq_singleton_directCVPEmbed_of_lt_half {p m n : ℕ} [Fact p.Prime]
    {H : Matrix (Fin m) (Fin n) (ZMod p)} {s : Fin m → ZMod p}
    {a e : Fin n → ZMod p} (ha : H *ᵥ a = s) (he : H *ᵥ e = s) (μ : ℝ)
    (hshort :
      ‖directCVPTarget a μ - directCVPEmbed a e‖ <
        shortestLatticeVectorNorm (directCVPLattice H) / 2) :
    cvpSolutions (directCVPLattice H) (directCVPTarget a μ) = {directCVPEmbed a e} := by
  let L := directCVPLattice H
  let v := directCVPTarget a μ
  let u₀ := directCVPEmbed a e
  have hu₀L : u₀ ∈ L := directCVPEmbed_mem_directCVPLattice ha he
  have hlt_all : ∀ w ∈ L, w ≠ u₀ → ‖v - u₀‖ < ‖v - w‖ := by
    intro w hwL hne
    have hdiff_mem : u₀ - w ∈ L := L.sub_mem hu₀L hwL
    have hdiff_ne : u₀ - w ≠ 0 := sub_ne_zero.mpr hne.symm
    have hlam : shortestLatticeVectorNorm L ≤ ‖u₀ - w‖ := by
      rw [shortestLatticeVectorNorm_def]
      exact csInf_le ⟨0, by rintro _ ⟨x, _, _, rfl⟩; exact norm_nonneg x⟩
        ⟨u₀ - w, hdiff_mem, hdiff_ne, rfl⟩
    have htri : ‖u₀ - w‖ ≤ ‖v - u₀‖ + ‖v - w‖ := by
      calc ‖u₀ - w‖ = ‖(u₀ - v) + (v - w)‖ := by congr 1; abel
        _ ≤ ‖u₀ - v‖ + ‖v - w‖ := norm_add_le _ _
        _ = ‖v - u₀‖ + ‖v - w‖ := by rw [norm_sub_rev]
    linarith
  ext w
  rw [mem_cvpSolutions_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hwL, hmin⟩
    by_contra hne
    exact not_lt_of_ge (hmin u₀ hu₀L) (hlt_all w hwL hne)
  · rintro rfl
    refine ⟨hu₀L, fun z hzL ↦ ?_⟩
    by_cases hze : z = u₀
    · rw [hze]
    · exact (hlt_all z hzL hze).le

/-- Gaussian-Heuristic pure-`CVP` radius comparison (`main.tex:1031-1033`): for prime `p`,
`0 < n`, and `k ≤ n`, `√n * D / 2 < √(n / (2 π e)) * (p ^ (n - k)) ^ (1 / n)` holds if and only
if `D < √(2 / (π e)) * p ^ (1 - k / n)`. -/
theorem gh_pure_cvp_radius_lt_iff {p n k : ℕ} [Fact p.Prime] (hn : 0 < n) (hk : k ≤ n) (D : ℝ) :
    Real.sqrt n * D / 2 <
        Real.sqrt ((n : ℝ) / (2 * Real.pi * Real.exp 1)) * ((p : ℝ) ^ (n - k)) ^ (1 / (n : ℝ)) ↔
      D < Real.sqrt (2 / (Real.pi * Real.exp 1)) * (p : ℝ) ^ (1 - (k : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hhalf_pos : 0 < Real.sqrt n / 2 := div_pos (Real.sqrt_pos.mpr hn_pos) zero_lt_two
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hvol_exp : ((p : ℝ) ^ (n - k)) ^ (1 / (n : ℝ)) = (p : ℝ) ^ (1 - (k : ℝ) / n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Nat.cast_sub hk, mul_one_div, sub_div,
      div_self hn_pos.ne']
  have hsqrt_split :
      Real.sqrt ((n : ℝ) / (2 * Real.pi * Real.exp 1)) =
        (Real.sqrt n / 2) * Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, div_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    ring
  rw [hvol_exp, hsqrt_split, show Real.sqrt n * D / 2 = (Real.sqrt n / 2) * D by ring,
    mul_assoc]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hhalf_pos.le, fun h ↦ mul_lt_mul_of_pos_left h hhalf_pos⟩

end AffineDiameterReduction

section MeanSquaredMinimization

/-- Mean `(∑_{r ∈ E} ℤ(r)) / |E|` of the canonical integer lifts of `E ⊆ ZMod p`. -/
noncomputable def restrictionMean {p : ℕ} (E : Finset (ZMod p)) : ℝ :=
  (∑ r ∈ E, (r.val : ℝ)) / (E.card : ℝ)

/-- Definitional unfolding of `restrictionMean`. -/
theorem restrictionMean_def {p : ℕ} (E : Finset (ZMod p)) :
    restrictionMean E = (∑ r ∈ E, (r.val : ℝ)) / (E.card : ℝ) := by rfl

/-- Variance `(∑_{r ∈ E} (ℤ(r) - restrictionMean E)^2) / |E|` of a uniform sample from `E`. -/
noncomputable def restrictionVariance {p : ℕ} (E : Finset (ZMod p)) : ℝ :=
  (∑ r ∈ E, ((r.val : ℝ) - restrictionMean E) ^ 2) / (E.card : ℝ)

/-- Definitional unfolding of `restrictionVariance`. -/
theorem restrictionVariance_def {p : ℕ} (E : Finset (ZMod p)) :
    restrictionVariance E =
      (∑ r ∈ E, ((r.val : ℝ) - restrictionMean E) ^ 2) / (E.card : ℝ) := by rfl

/-- `restrictionVariance E` is always nonnegative. -/
theorem restrictionVariance_nonneg {p : ℕ} (E : Finset (ZMod p)) :
    0 ≤ restrictionVariance E := by
  rw [restrictionVariance_def]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

private lemma card_piFinset_coord_eq {α : Type*} [DecidableEq α] (E : Finset α) {n : ℕ}
    (i : Fin n) {r : α} (hr : r ∈ E) :
    ((Fintype.piFinset fun _ : Fin n ↦ E).filter fun e ↦ e i = r).card = E.card ^ (n - 1) := by
  let S := Fintype.piFinset fun _ : Fin n ↦ E
  let Rest := Fintype.piFinset fun _ : {j : Fin n // j ≠ i} ↦ E
  have hcard_compl : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hbij : (S.filter fun e ↦ e i = r).card = Rest.card := by
    refine Finset.card_bij (fun e _ ↦ fun j : {j : Fin n // j ≠ i} ↦ e j.1) ?_ ?_ ?_
    · intro e he
      exact Fintype.mem_piFinset.mpr fun j ↦
        (Fintype.mem_piFinset.mp (Finset.mem_filter.mp he).1) j.1
    · intro e₁ he₁ e₂ he₂ h
      ext j
      by_cases hji : j = i
      · rw [hji, (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2]
      · exact congrFun h ⟨j, hji⟩
    · intro g hg
      let e : Fin n → α := fun j ↦ if hji : j = i then r else g ⟨j, hji⟩
      refine ⟨e, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, by simp [e]⟩,
        funext fun ⟨j, hji⟩ ↦ by simp [e, hji]⟩
      by_cases hji : j = i
      · simp [e, hji, hr]
      · simp [e, hji, (Fintype.mem_piFinset.mp hg) ⟨j, hji⟩]
  dsimp only [Rest] at hbij
  rw [hbij, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, hcard_compl]

private lemma sum_piFinset_coord_apply {α : Type*} (E : Finset α) {n : ℕ}
    (i : Fin n) (f : α → ℝ) :
    (∑ e ∈ Fintype.piFinset fun _ : Fin n ↦ E, f (e i)) =
      (E.card : ℝ) ^ (n - 1) * ∑ r ∈ E, f r := by
  classical
  let S := Fintype.piFinset fun _ : Fin n ↦ E
  have hbi : S = E.biUnion fun r ↦ S.filter fun e ↦ e i = r := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    exact ⟨fun he ↦ ⟨e i, (Fintype.mem_piFinset.mp he) i, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  have hdisj : Set.PairwiseDisjoint (E : Set α) fun r ↦ S.filter fun e ↦ e i = r :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ he₁ he₂ ↦
      hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  change (∑ e ∈ S, f (e i)) = _
  rw [hbi, Finset.sum_biUnion hdisj]
  calc ∑ r ∈ E, ∑ e ∈ S.filter (fun e ↦ e i = r), f (e i)
      = ∑ r ∈ E, ∑ _e ∈ S.filter (fun e ↦ e i = r), f r :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun _ he ↦
          by rw [(Finset.mem_filter.mp he).2]
    _ = ∑ r ∈ E, (E.card : ℝ) ^ (n - 1) * f r := Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, card_piFinset_coord_eq E i hr, Nat.cast_pow]
    _ = (E.card : ℝ) ^ (n - 1) * ∑ r ∈ E, f r := (Finset.mul_sum _ _ _).symm

/-- Exact Bochner integral expectation of the squared Euclidean distance over uniform
`e ∼ E^n`. -/
theorem integral_sq_dist_uniformOfFinset {p n : ℕ} {E : Finset (ZMod p)} (hE : E.Nonempty)
    (μ : ℝ) :
    (∫ e, (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)
      ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)) =
      ((n : ℝ) / (E.card : ℝ)) * ∑ r ∈ E, ((r.val : ℝ) - μ) ^ 2 := by
  classical
  cases n with
  | zero => simp
  | succ m =>
    let S := Fintype.piFinset fun _ : Fin (m + 1) ↦ E
    rw [← Finset.uniformOn_coe_finset_eq_uniformOfFinset, Finset.integral_uniformOn_finset,
      smul_eq_mul]
    have hswap :
        (∑ e ∈ S, ∑ i : Fin (m + 1), (((e i).val : ℝ) - μ) ^ 2) =
          ∑ i : Fin (m + 1), ∑ e ∈ S, (((e i).val : ℝ) - μ) ^ 2 := Finset.sum_comm
    rw [hswap]
    have hcoord :
        (∑ i : Fin (m + 1), ∑ e ∈ S, (((e i).val : ℝ) - μ) ^ 2) =
          ((m + 1 : ℕ) : ℝ) * ((E.card : ℝ) ^ m * ∑ r ∈ E, ((r.val : ℝ) - μ) ^ 2) := by
      calc ∑ i : Fin (m + 1), ∑ e ∈ S, (((e i).val : ℝ) - μ) ^ 2
          = ∑ _i : Fin (m + 1), ((E.card : ℝ) ^ m * ∑ r ∈ E, ((r.val : ℝ) - μ) ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simpa using sum_piFinset_coord_apply E i fun r : ZMod p ↦ ((r.val : ℝ) - μ) ^ 2
        _ = ((m + 1 : ℕ) : ℝ) * ((E.card : ℝ) ^ m * ∑ r ∈ E, ((r.val : ℝ) - μ) ^ 2) := by
            simp
    have hcardS : (S.card : ℝ) = (E.card : ℝ) ^ (m + 1) := by
      rw [Fintype.card_piFinset_const, Nat.cast_pow]
    have hE0 : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE)
    rw [hcoord, hcardS, pow_succ']
    field_simp [hE0]

/-- Bias-variance decomposition of the expected squared distance over `e ∼ E^n`. -/
theorem integral_sq_dist_eq_variance_add_sq {p n : ℕ} {E : Finset (ZMod p)} (hE : E.Nonempty)
    (μ : ℝ) :
    (∫ e, (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)
      ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)) =
      (n : ℝ) * restrictionVariance E + (n : ℝ) * (μ - restrictionMean E) ^ 2 := by
  rw [integral_sq_dist_uniformOfFinset hE μ]
  have hE0 : (E.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE)
  let m := restrictionMean E
  have hsum_val : ∑ r ∈ E, (r.val : ℝ) = (E.card : ℝ) * m := by
    dsimp only [m]
    rw [restrictionMean_def, mul_div_cancel₀ _ hE0]
  have hsum_cent : ∑ r ∈ E, ((r.val : ℝ) - m) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_val, Finset.sum_const, nsmul_eq_mul, sub_self]
  have hexpand :
      ∑ r ∈ E, ((r.val : ℝ) - μ) ^ 2 =
        (E.card : ℝ) * restrictionVariance E + (E.card : ℝ) * (μ - m) ^ 2 := by
    have hterm : ∀ r : ZMod p,
        ((r.val : ℝ) - μ) ^ 2 =
          ((r.val : ℝ) - m) ^ 2 + 2 * (m - μ) * ((r.val : ℝ) - m) + (μ - m) ^ 2 := by
      intro r; ring
    calc ∑ r ∈ E, ((r.val : ℝ) - μ) ^ 2
        = ∑ r ∈ E, (((r.val : ℝ) - m) ^ 2 +
            2 * (m - μ) * ((r.val : ℝ) - m) + (μ - m) ^ 2) :=
          Finset.sum_congr rfl fun r _ ↦ hterm r
      _ = (∑ r ∈ E, ((r.val : ℝ) - m) ^ 2) +
            2 * (m - μ) * (∑ r ∈ E, ((r.val : ℝ) - m)) + (E.card : ℝ) * (μ - m) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ = (E.card : ℝ) * restrictionVariance E + (E.card : ℝ) * (μ - m) ^ 2 := by
          rw [hsum_cent, mul_zero, add_zero]
          dsimp only [m]
          rw [restrictionVariance_def, mul_div_cancel₀ _ hE0]
  rw [hexpand]
  dsimp only [m]
  field_simp [hE0]

/-- At `μ = restrictionMean E`, the expected squared distance equals
`n * restrictionVariance E`. -/
theorem integral_sq_dist_at_restrictionMean {p n : ℕ} {E : Finset (ZMod p)}
    (hE : E.Nonempty) :
    (∫ e, (∑ i : Fin n, (((e i).val : ℝ) - restrictionMean E) ^ 2)
      ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)) =
      (n : ℝ) * restrictionVariance E := by
  rw [integral_sq_dist_eq_variance_add_sq hE]
  simp

/-- Global minimization of the expected squared distance at `μ = restrictionMean E`. -/
theorem integral_sq_dist_min_at_restrictionMean {p n : ℕ} {E : Finset (ZMod p)}
    (hE : E.Nonempty) (μ : ℝ) :
    (∫ e, (∑ i : Fin n, (((e i).val : ℝ) - restrictionMean E) ^ 2)
      ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)) ≤
      ∫ e, (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)
        ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E) := by
  rw [integral_sq_dist_at_restrictionMean hE, integral_sq_dist_eq_variance_add_sq hE μ]
  have hnonneg : 0 ≤ (n : ℝ) * (μ - restrictionMean E) ^ 2 :=
    mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
  linarith

/-- `IsMinOn` packaging for `restrictionMean E` as a global minimizer of expected squared
distance. -/
theorem isMinOn_integral_sq_dist {p n : ℕ} {E : Finset (ZMod p)} (hE : E.Nonempty) :
    IsMinOn
      (fun μ : ℝ ↦ ∫ e, (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)
        ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E))
      Set.univ (restrictionMean E) :=
  fun μ _ ↦ integral_sq_dist_min_at_restrictionMean hE μ

/-- Unique global minimization: for `0 < n` and nonempty `E`, the expected squared distance
equals `n * restrictionVariance E` if and only if `μ = restrictionMean E`. -/
theorem integral_sq_dist_eq_min_iff {p n : ℕ} {E : Finset (ZMod p)} (hE : E.Nonempty)
    (hn : 0 < n) {μ : ℝ} :
    (∫ e, (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)
        ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)) =
        (n : ℝ) * restrictionVariance E ↔
      μ = restrictionMean E := by
  rw [integral_sq_dist_eq_variance_add_sq hE μ]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  constructor
  · intro h
    have h0 : (n : ℝ) * (μ - restrictionMean E) ^ 2 = 0 := by linarith
    have hsq : (μ - restrictionMean E) ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left hn_pos.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · rintro rfl
    simp

/-- For `0 < n` and nonempty `E`, `μ` globally minimizes the expected squared distance over `ℝ`
if and only if `μ = restrictionMean E`. -/
theorem isMinOn_integral_sq_dist_iff_eq_restrictionMean {p n : ℕ} {E : Finset (ZMod p)}
    (hE : E.Nonempty) (hn : 0 < n) {μ : ℝ} :
    IsMinOn
      (fun ν : ℝ ↦ ∫ e, (∑ i : Fin n, (((e i).val : ℝ) - ν) ^ 2)
        ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E))
      Set.univ μ ↔
      μ = restrictionMean E := by
  constructor
  · intro hmin
    have hle :
        (∫ e, (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)
          ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E)) ≤
          (n : ℝ) * restrictionVariance E := by
      rw [← integral_sq_dist_at_restrictionMean hE]
      exact hmin (Set.mem_univ (restrictionMean E))
    have hge :
        (n : ℝ) * restrictionVariance E ≤
          ∫ e, (∑ i : Fin n, (((e i).val : ℝ) - μ) ^ 2)
            ∂MeasureTheory.Measure.uniformOfFinset (Fintype.piFinset fun _ : Fin n ↦ E) := by
      rw [← integral_sq_dist_at_restrictionMean hE]
      exact integral_sq_dist_min_at_restrictionMean hE μ
    exact (integral_sq_dist_eq_min_iff hE hn).mp (le_antisymm hle hge)
  · rintro rfl
    exact isMinOn_integral_sq_dist hE

end MeanSquaredMinimization

end Papers.arxiv_2604_09292
