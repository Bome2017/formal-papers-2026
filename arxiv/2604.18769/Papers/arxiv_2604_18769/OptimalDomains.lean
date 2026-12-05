module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Troyanov, "The Isoperimetric Problem
   in Regular Trees", arXiv:2604.18769, https://arxiv.org/abs/2604.18769. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18769.IsoperimetricProfile

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Domains and Boundary Branching Excess

Section 4 formalization (excluding Figures 2a/2b) for Marc Troyanov,
*The Isoperimetric Problem in Regular Trees* (`arXiv:2604.18769`,
`RegularTrees.tex`), using standard Lean axioms.

## Main declarations

- **Optimal domains**: `IsOptimalDomain`, `isOptimalDomain_def`, `isOptimalDomain_iff`,
  `IsOptimalDomain.isDomain`, `IsOptimalDomain.ncard_innerBoundary_eq`,
  `Iso.innerIsoperimetricProfile_eq`, `Iso.isOptimalDomain_iff`.
- **Metric balls in regular trees**: `metricBall_isDomain`, `ncard_innerBoundary_metricBall`,
  `ncard_metricBall_mul_sub_two`, `ncard_metricBall_eq_div`, `ncard_metricBall_real`,
  `ncard_metricBall_two`, `ncard_innerBoundary_metricBall_mul_eq`,
  `ncard_innerBoundary_metricBall_eq_profile_real`, `metricBall_isOptimalDomain`.
- **Boundary branching excess**: `tau`, `tau_def`,
  `tau_eq_sum_boundaryFinset`, `tau_eq_sum_residualBoundaryFinset`, `Iso.tau_image`,
  `tau_eq_zero_iff_residualBoundary_empty`, `tau_eq_zero_iff_isFullDomain`.
- **Exact formula and bounds**: `tau_add_ncard_outerBoundary`,
  `tau_formula_nat`, `tau_formula_int`, `ncard_innerBoundary_le_iff_tau_le`,
  `ncard_residualBoundary_le_tau`, `tau_le_ncard_sub_two`, `tau_eq_ncard_sub_two_iff`.
- **Optimality criterion**: `isOptimalDomain_iff_tau_le`.
- **Immediate optimal families**: `isOptimalDomain_of_ncard_le`,
  `isOptimalDomain_of_isFullDomain`, `isOptimalDomain_of_ncard_residualBoundary_eq_one`,
  `ncard_residualBoundary_le_of_isOptimalDomain`.

## Source correspondence

Corresponds to Section 4 (`\label{sec.optimaldomains}`, `RegularTrees.tex:677-821`):
- Optimal domains (`RegularTrees.tex:680-684`): `IsOptimalDomain`.
- Metric balls (`RegularTrees.tex:686-696`): `metricBall_isDomain`,
  `ncard_innerBoundary_metricBall`, `ncard_metricBall_mul_sub_two`, `ncard_metricBall_eq_div`,
  `ncard_metricBall_real`, `ncard_innerBoundary_metricBall_eq_profile_real`,
  `metricBall_isOptimalDomain`.
- Boundary branching excess (`\label{def.tau}`,
  `RegularTrees.tex:697-707`): `tau`, `tau_eq_sum_boundaryFinset`,
  `tau_eq_sum_residualBoundaryFinset`.
- `\label{lem.tau-formula}`, `\label{inequtau1}`
  (`RegularTrees.tex:712-748`): `tau_formula_nat`, `tau_formula_int`,
  `ncard_innerBoundary_le_iff_tau_le`, `ncard_residualBoundary_le_tau`,
  `tau_le_ncard_sub_two`, `tau_eq_ncard_sub_two_iff`.
- `\label{CritereIsop}`, `\label{ineq:tau-optimal}` (`RegularTrees.tex:753-780`):
  `isOptimalDomain_iff_tau_le`.
- `\label{CorcritereIsop}` (`RegularTrees.tex:790-817`):
  `isOptimalDomain_of_ncard_le` (a), `isOptimalDomain_of_isFullDomain` (b),
  `isOptimalDomain_of_ncard_residualBoundary_eq_one` (c),
  `ncard_residualBoundary_le_of_isOptimalDomain` (d).

## Formalization Notes

None for Section 4.
-/

public section

namespace Papers.arxiv_2604_18769

open SimpleGraph

/-! ### 1. Optimal Domains -/

section OptimalDomainDefs

variable {V W : Type*}

/-- A domain `D` in a simple graph `G` is **isoperimetrically optimal** (an **optimal domain**)
if it achieves minimal inner vertex boundary among all domains of the same cardinality, i.e.
`|∂D| = I_G(|D|)`. -/
def IsOptimalDomain (G : SimpleGraph V) (D : Set V) : Prop :=
  IsDomain G D ∧ (G.innerBoundary D).ncard = innerIsoperimetricProfile G D.ncard

/-- Definitional expansion of `IsOptimalDomain`. -/
theorem isOptimalDomain_def (G : SimpleGraph V) (D : Set V) :
    IsOptimalDomain G D =
      (IsDomain G D ∧ (G.innerBoundary D).ncard = innerIsoperimetricProfile G D.ncard) := by
  rfl

/-- Equivalence characterization of `IsOptimalDomain`. -/
@[simp]
theorem isOptimalDomain_iff {G : SimpleGraph V} {D : Set V} :
    IsOptimalDomain G D ↔
      IsDomain G D ∧ (G.innerBoundary D).ncard = innerIsoperimetricProfile G D.ncard := by
  rfl

/-- An optimal domain is a domain. -/
theorem IsOptimalDomain.isDomain {G : SimpleGraph V} {D : Set V} (hopt : IsOptimalDomain G D) :
    IsDomain G D :=
  (isOptimalDomain_iff.mp hopt).1

/-- An optimal domain attains the inner isoperimetric profile at its cardinality. -/
theorem IsOptimalDomain.ncard_innerBoundary_eq {G : SimpleGraph V} {D : Set V}
    (hopt : IsOptimalDomain G D) :
    (G.innerBoundary D).ncard = innerIsoperimetricProfile G D.ncard :=
  (isOptimalDomain_iff.mp hopt).2

/-- Graph isomorphisms preserve the inner isoperimetric profile. -/
theorem Iso.innerIsoperimetricProfile_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : innerIsoperimetricProfile H k = innerIsoperimetricProfile G k := by
  rw [innerIsoperimetricProfile_def, innerIsoperimetricProfile_def]
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨D, hD, hcard, hbd⟩
    refine ⟨e.symm '' D, (Iso.isDomain_image_iff e.symm D).mpr hD, ?_, ?_⟩
    · rwa [Set.ncard_image_of_injective D e.symm.injective]
    · rwa [← Iso.image_innerBoundary e.symm D, Set.ncard_image_of_injective _ e.symm.injective]
  · rintro ⟨D, hD, hcard, hbd⟩
    refine ⟨e '' D, (Iso.isDomain_image_iff e D).mpr hD, ?_, ?_⟩
    · rwa [Set.ncard_image_of_injective D e.injective]
    · rwa [← Iso.image_innerBoundary e D, Set.ncard_image_of_injective _ e.injective]

/-- Graph isomorphisms preserve optimal domains. -/
theorem Iso.isOptimalDomain_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (D : Set V) : IsOptimalDomain H (e '' D) ↔ IsOptimalDomain G D := by
  rw [Papers.arxiv_2604_18769.isOptimalDomain_iff,
    Papers.arxiv_2604_18769.isOptimalDomain_iff, Iso.isDomain_image_iff e D,
    ← Iso.image_innerBoundary e D, Set.ncard_image_of_injective _ e.injective,
    Set.ncard_image_of_injective D e.injective, Iso.innerIsoperimetricProfile_eq e]

/-- Every singleton domain in a locally finite `d`-regular tree (`2 ≤ d`) is optimal. -/
theorem isOptimalDomain_of_ncard_eq_one {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h1 : D.ncard = 1) : IsOptimalDomain T D := by
  rw [isOptimalDomain_iff]
  refine ⟨hD, ?_⟩
  rw [h1, innerIsoperimetricProfile_one hT hreg hd]
  have hle : (T.innerBoundary D).ncard ≤ 1 := h1 ▸ hD.ncard_innerBoundary_le
  have hge : 1 ≤ (T.innerBoundary D).ncard := hD.one_le_ncard_innerBoundary hT hreg hd
  omega

end OptimalDomainDefs

/-! ### 2. Metric Balls in Regular Trees -/

section MetricBalls

variable {V : Type*}

/-- Every metric ball `T.metricBall x r` in a locally finite tree `T` is a domain. -/
theorem metricBall_isDomain {T : SimpleGraph V} [T.LocallyFinite] (hT : T.IsTree)
    (x : V) (r : ℕ) : IsDomain T (T.metricBall x r) :=
  isDomain_iff.mpr ⟨T.finite_metricBall x r, hT.connected_induce_metricBall x r⟩

/-- Inner boundary cardinality of a positive-radius metric ball in a locally finite `d`-regular
tree (`2 ≤ d`): `|∂B(x, r)| = d (d - 1)^{r - 1}`. -/
theorem ncard_innerBoundary_metricBall {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    (x : V) {r : ℕ} (hr : 1 ≤ r) :
    (T.innerBoundary (T.metricBall x r)).ncard = d * (d - 1) ^ (r - 1) := by
  rw [hT.innerBoundary_metricBall_eq_metricSphere hreg hd x r,
    hT.ncard_metricSphere_of_isRegularOfDegree hreg x r]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private theorem geom_sum_mul_sub_two {d : ℕ} (hd : 2 ≤ d) (r : ℕ) :
    (d - 2) * ∑ j ∈ Finset.range r, (d - 1) ^ j = (d - 1) ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hpow : 1 ≤ (d - 1) ^ r := Nat.one_le_pow r (d - 1) (by omega)
    have hstep : (d - 1) ^ r + (d - 2) * (d - 1) ^ r = (d - 1) ^ (r + 1) := by
      have hd1 : d - 1 = 1 + (d - 2) := by omega
      rw [pow_succ', hd1, add_mul, one_mul]
    omega

/-- Exact identity for the cardinality of a metric ball in a locally finite `d`-regular tree
(`2 ≤ d`), valid without division for all `d ≥ 2`:
`(d - 2) |B(x, r)| = (d - 2) + d ((d - 1)^r - 1)`. -/
theorem ncard_metricBall_mul_sub_two {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    (x : V) (r : ℕ) :
    (d - 2) * (T.metricBall x r).ncard = (d - 2) + d * ((d - 1) ^ r - 1) := by
  rw [hT.ncard_metricBall_of_isRegularOfDegree hreg x r, mul_add, mul_one,
    ← mul_assoc, mul_comm (d - 2) d, mul_assoc, geom_sum_mul_sub_two hd r]

/-- Closed-form cardinality of a metric ball in a locally finite `d`-regular tree for `d ≥ 3`:
`|B(x, r)| = 1 + d ((d - 1)^r - 1) / (d - 2)`. -/
theorem ncard_metricBall_eq_div {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 3 ≤ d)
    (x : V) (r : ℕ) :
    (T.metricBall x r).ncard = 1 + d * ((d - 1) ^ r - 1) / (d - 2) := by
  have hpos : 0 < d - 2 := by omega
  rw [hT.ncard_metricBall_of_isRegularOfDegree hreg x r, ← geom_sum_mul_sub_two (by omega) r,
    ← mul_assoc, mul_comm d (d - 2), mul_assoc, Nat.mul_div_right _ hpos]

/-- Real-valued closed-form cardinality of a metric ball in a locally finite `d`-regular tree
for `d ≥ 3`: `|B(x, r)| = 1 + d ((d - 1)^r - 1) / (d - 2)`. -/
theorem ncard_metricBall_real {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 3 ≤ d)
    (x : V) (r : ℕ) :
    ((T.metricBall x r).ncard : ℝ) =
      1 + (d : ℝ) * (((d : ℝ) - 1) ^ r - 1) / ((d : ℝ) - 2) := by
  have hden : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hpow : 1 ≤ (d - 1) ^ r := Nat.one_le_pow r (d - 1) (by omega)
  have hmul : (((d - 2) * (T.metricBall x r).ncard : ℕ) : ℝ) =
      (((d - 2) + d * ((d - 1) ^ r - 1) : ℕ) : ℝ) := by
    exact_mod_cast ncard_metricBall_mul_sub_two hT hreg (by omega) x r
  push_cast [show 2 ≤ d by omega, show 1 ≤ d by omega, hpow] at hmul
  field_simp [hden.ne']
  linarith

/-- Cardinality of a metric ball of radius `r` in a `2`-regular tree: `|B(x, r)| = 2r + 1`. -/
theorem ncard_metricBall_two {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) (hreg : T.IsRegularOfDegree 2) (x : V) (r : ℕ) :
    (T.metricBall x r).ncard = 2 * r + 1 := by
  rw [hT.ncard_metricBall_of_isRegularOfDegree hreg x r]
  simp only [Nat.reduceSub, one_pow, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-- Exact natural-number boundary-size identity for positive-radius metric balls in a `d`-regular
tree (`2 ≤ d`): `(d - 2) |B(x, r)| + 2 = (d - 1) |∂B(x, r)|`. -/
theorem ncard_innerBoundary_metricBall_mul_eq {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    (x : V) {r : ℕ} (hr : 1 ≤ r) :
    (d - 2) * (T.metricBall x r).ncard + 2 =
      (d - 1) * (T.innerBoundary (T.metricBall x r)).ncard := by
  rw [ncard_metricBall_mul_sub_two hT hreg hd x r,
    ncard_innerBoundary_metricBall hT hreg hd x hr]
  have hpow : 1 ≤ (d - 1) ^ r := Nat.one_le_pow r (d - 1) (by omega)
  have hmul : (d - 1) * (d * (d - 1) ^ (r - 1)) = d * (d - 1) ^ r := by
    calc
      (d - 1) * (d * (d - 1) ^ (r - 1)) = d * ((d - 1) * (d - 1) ^ (r - 1)) := by ring
      _ = d * (d - 1) ^ (r - 1 + 1) := by rw [← pow_succ']
      _ = d * (d - 1) ^ r := by rw [Nat.sub_add_cancel hr]
  rw [hmul]
  zify [hd, hpow]
  ring

/-- Real-valued exact profile attainment for positive-radius metric balls in a `d`-regular tree
(`2 ≤ d`): `|∂B(x, r)| = ((d - 2) |B(x, r)| + 2) / (d - 1)`. -/
theorem ncard_innerBoundary_metricBall_eq_profile_real {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    (x : V) {r : ℕ} (hr : 1 ≤ r) :
    ((T.innerBoundary (T.metricBall x r)).ncard : ℝ) =
      (((d : ℝ) - 2) * (T.metricBall x r).ncard + 2) / ((d : ℝ) - 1) := by
  have hden : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have heq : ((((d - 2) * (T.metricBall x r).ncard + 2 : ℕ) : ℝ)) =
      ((((d - 1) * (T.innerBoundary (T.metricBall x r)).ncard : ℕ) : ℝ)) := by
    exact_mod_cast ncard_innerBoundary_metricBall_mul_eq hT hreg hd x hr
  push_cast [hd, show 1 ≤ d by omega] at heq
  rw [eq_div_iff hden.ne']
  linarith

/-- Every metric ball `T.metricBall x r` (for any radius `r : ℕ`) in a locally finite
`d`-regular tree (`2 ≤ d`) is an optimal domain. -/
theorem metricBall_isOptimalDomain {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    (x : V) (r : ℕ) : IsOptimalDomain T (T.metricBall x r) := by
  have hD : IsDomain T (T.metricBall x r) := metricBall_isDomain hT x r
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine isOptimalDomain_of_ncard_eq_one hT hreg hd hD ?_
    rw [hT.ncard_metricBall_of_isRegularOfDegree hreg x 0]
    simp
  · have h2 : 2 ≤ (T.metricBall x r).ncard := by
      rw [hT.ncard_metricBall_of_isRegularOfDegree hreg x r]
      have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr hr
      have hsum : 1 ≤ ∑ j ∈ Finset.range r, (d - 1) ^ j := by
        calc
          1 = (d - 1) ^ 0 := (pow_zero _).symm
          _ ≤ ∑ j ∈ Finset.range r, (d - 1) ^ j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
      have hmul : 2 ≤ d * ∑ j ∈ Finset.range r, (d - 1) ^ j := by
        calc
          2 ≤ d * 1 := by omega
          _ ≤ d * ∑ j ∈ Finset.range r, (d - 1) ^ j := Nat.mul_le_mul_left d hsum
      omega
    rw [isOptimalDomain_iff]
    refine ⟨hD, ?_⟩
    rw [innerIsoperimetricProfile_eq_ceil hT hreg hd h2,
      ← ncard_innerBoundary_metricBall_eq_profile_real hT hreg hd x hr, Nat.ceil_natCast]

end MetricBalls

/-! ### 3. Boundary Branching Excess -/

section BoundaryBranchingExcess

variable {V W : Type*}

/-- The **boundary branching excess** of a vertex subset `D` in `G`:
`τ(D) = ∑ x ∈ ∂D, (deg_D(x) - 1)` when `∂D` is finite (and `0` otherwise). -/
noncomputable def tau (G : SimpleGraph V) (D : Set V) : ℕ :=
  let _ := Classical.propDecidable (G.innerBoundary D).Finite
  if hD : (G.innerBoundary D).Finite then ∑ x ∈ hD.toFinset, (degIn G D x - 1) else 0

/-- Definitional expansion of `tau`. -/
theorem tau_def (G : SimpleGraph V) (D : Set V) :
    tau G D =
      let _ := Classical.propDecidable (G.innerBoundary D).Finite
      if hD : (G.innerBoundary D).Finite then ∑ x ∈ hD.toFinset, (degIn G D x - 1) else 0 := by
  rfl

/-- Sum representation of `tau` over `boundaryFinset G hD`. -/
theorem tau_eq_sum_boundaryFinset {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D) :
    tau G D = ∑ x ∈ boundaryFinset G hD, (degIn G D x - 1) := by
  rw [tau_def]
  dsimp only
  split_ifs with hfin
  · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext x
    rw [Set.Finite.mem_toFinset, mem_boundaryFinset]
  · exact absurd (G.finite_innerBoundary_of_finite hD.finite) hfin

/-- Residual-boundary sum representation of `tau`:
for any domain `D` with `|D| ≥ 2`, `τ(D) = ∑ x ∈ R(D), (deg_D(x) - 1)`. -/
theorem tau_eq_sum_residualBoundaryFinset {G : SimpleGraph V} {D : Set V} (hD : IsDomain G D)
    (h2 : 2 ≤ D.ncard) :
    tau G D = ∑ x ∈ residualBoundaryFinset G hD, (degIn G D x - 1) := by
  rw [tau_eq_sum_boundaryFinset hD]
  symm
  refine Finset.sum_subset (fun x hx ↦ ?_) (fun x hxB hxR ↦ ?_)
  · rw [mem_boundaryFinset]
    exact residualBoundary_subset_innerBoundary G D ((mem_residualBoundaryFinset hD).mp hx)
  · rw [mem_boundaryFinset] at hxB
    rw [mem_residualBoundaryFinset, mem_residualBoundary_iff] at hxR
    have hpos := degIn_pos_of_isDomain hD h2 (G.innerBoundary_subset D hxB)
    have hlt : ¬ (2 ≤ degIn G D x) := fun hge ↦ hxR ⟨hxB, hge⟩
    omega

/-- Graph isomorphisms preserve the boundary branching excess `tau`. -/
theorem Iso.tau_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (D : Set V) :
    tau H (e '' D) = tau G D := by
  classical
  have hfin_iff : (H.innerBoundary (e '' D)).Finite ↔ (G.innerBoundary D).Finite := by
    rw [← Iso.image_innerBoundary e D, Set.finite_image_iff e.injective.injOn]
  rw [tau_def, tau_def]
  dsimp only
  split_ifs with hH hG hG
  · have hmap : hH.toFinset = hG.toFinset.image e := by
      ext w
      rw [Set.Finite.mem_toFinset, ← Iso.image_innerBoundary e D, Finset.mem_image]
      simp only [Set.mem_image, Set.Finite.mem_toFinset]
    rw [hmap, Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [Iso.degIn_image e D x]
  · exact absurd (hfin_iff.mp hH) hG
  · exact absurd (hfin_iff.mpr hG) hH
  · rfl

/-- For a domain `D` with `|D| ≥ 2`, `τ(D) = 0` if and only if its residual boundary is empty. -/
theorem tau_eq_zero_iff_residualBoundary_empty {G : SimpleGraph V} {D : Set V}
    (hD : IsDomain G D) (h2 : 2 ≤ D.ncard) :
    tau G D = 0 ↔ residualBoundary G D = ∅ := by
  rw [tau_eq_sum_residualBoundaryFinset hD h2, Finset.sum_eq_zero_iff]
  constructor
  · intro hzero
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hxR
    have hge : 2 ≤ degIn G D x := (mem_residualBoundary_iff.mp hxR).2
    have hz := hzero x ((mem_residualBoundaryFinset hD).mpr hxR)
    omega
  · intro hempty x hx
    rw [mem_residualBoundaryFinset, hempty] at hx
    exact absurd hx (Set.notMem_empty x)

/-- For a domain `D` with `|D| ≥ 2`, `τ(D) = 0` if and only if `D` is a full domain. -/
theorem tau_eq_zero_iff_isFullDomain {G : SimpleGraph V} {D : Set V}
    (hD : IsDomain G D) (h2 : 2 ≤ D.ncard) :
    tau G D = 0 ↔ IsFullDomain G D := by
  rw [tau_eq_zero_iff_residualBoundary_empty hD h2, isFullDomain_iff_residualBoundary_empty]
  exact ⟨fun h ↦ ⟨hD, h2, h⟩, fun h ↦ h.2.2⟩

end BoundaryBranchingExcess

/-! ### 4. Branching Excess Formula and Bounds -/

section TauFormula

variable {V : Type*}

/-- Relation between `τ(D)`, the outer boundary `|∂'D|`, and the inner boundary `|∂D|` in a
locally finite `d`-regular tree (`|D| ≥ 2`): `τ(D) + |∂'D| = (d - 1) |∂D|`. -/
theorem tau_add_ncard_outerBoundary {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    tau T D + (T.outerBoundary D).ncard = (d - 1) * (T.innerBoundary D).ncard := by
  rw [tau_eq_sum_boundaryFinset hD, ncard_outerBoundary_eq_sum_innerBoundary hT hreg hD,
    ← Finset.sum_add_distrib]
  have hterm : ∑ x ∈ boundaryFinset T hD, ((degIn T D x - 1) + (d - degIn T D x)) =
      ∑ _x ∈ boundaryFinset T hD, (d - 1) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxB := (mem_boundaryFinset T hD).mp hx
    have hpos := degIn_pos_of_isDomain hD h2 (T.innerBoundary_subset D hxB)
    have hlt := degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree hreg hxB
    omega
  rw [hterm, Finset.sum_const, smul_eq_mul, card_boundaryFinset, mul_comm]

/-- **Lemma (`\label{lem.tau-formula}`, natural-number form)**: for any domain `D` (`|D| ≥ 2`) in
a locally finite `d`-regular tree (`2 ≤ d`),
`τ(D) + (d - 2) |D| + 2 = (d - 1) |∂D|`. -/
theorem tau_formula_nat {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    tau T D + (d - 2) * D.ncard + 2 = (d - 1) * (T.innerBoundary D).ncard := by
  have h := tau_add_ncard_outerBoundary hT hreg hD h2
  rw [ncard_outerBoundary_eq_of_isDomain hT hreg hd hD] at h
  omega

/-- **Lemma**: for any domain `D`
(`|D| ≥ 2`) in a locally finite `d`-regular tree (`2 ≤ d`),
`τ(D) = (d - 1) |∂D| - (d - 2) |D| - 2`. -/
theorem tau_formula_int {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    (tau T D : ℤ) =
      ((d : ℤ) - 1) * (T.innerBoundary D).ncard - ((d : ℤ) - 2) * D.ncard - 2 := by
  have hnat := tau_formula_nat hT hreg hd hD h2
  zify [hd, show 1 ≤ d by omega] at hnat
  linarith

/-- Among domains of the same cardinality `k ≥ 2` in a locally finite `d`-regular tree (`2 ≤ d`),
boundary size is monotonic with respect to `τ`: `|∂D₁| ≤ |∂D₂| ↔ τ(D₁) ≤ τ(D₂)`. -/
theorem ncard_innerBoundary_le_iff_tau_le {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D₁ D₂ : Set V} (hD₁ : IsDomain T D₁) (hD₂ : IsDomain T D₂)
    (h2 : 2 ≤ D₁.ncard) (heq : D₁.ncard = D₂.ncard) :
    (T.innerBoundary D₁).ncard ≤ (T.innerBoundary D₂).ncard ↔ tau T D₁ ≤ tau T D₂ := by
  have h1 := tau_formula_nat hT hreg hd hD₁ h2
  have h2' := tau_formula_nat hT hreg hd hD₂ (heq ▸ h2)
  rw [← heq] at h2'
  have hd1 : 0 < d - 1 := by omega
  constructor
  · intro hle
    have hmul := Nat.mul_le_mul_left (d - 1) hle
    omega
  · intro hle
    exact Nat.le_of_mul_le_mul_left (by omega) hd1

/-- Lower bound in `\label{inequtau1}`: for any domain `D` with `|D| ≥ 2`, `|R(D)| ≤ τ(D)`. -/
theorem ncard_residualBoundary_le_tau {G : SimpleGraph V} {D : Set V}
    (hD : IsDomain G D) (h2 : 2 ≤ D.ncard) :
    (residualBoundary G D).ncard ≤ tau G D := by
  rw [tau_eq_sum_residualBoundaryFinset hD h2, ← card_residualBoundaryFinset G hD]
  calc
    (residualBoundaryFinset G hD).card = ∑ _x ∈ residualBoundaryFinset G hD, 1 := by simp
    _ ≤ ∑ x ∈ residualBoundaryFinset G hD, (degIn G D x - 1) := by
      refine Finset.sum_le_sum fun x hx ↦ ?_
      have hge := (mem_residualBoundary_iff.mp ((mem_residualBoundaryFinset hD).mp hx)).2
      omega

private theorem sum_degIn_sub_one_eq_ncard_sub_two {T : SimpleGraph V} (hT : T.IsTree)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    ∑ x ∈ domainFinset hD, (degIn T D x - 1) = D.ncard - 2 := by
  have hadd : ∑ x ∈ domainFinset hD, (degIn T D x - 1) + ∑ _x ∈ domainFinset hD, 1 =
      ∑ x ∈ domainFinset hD, degIn T D x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hpos := degIn_pos_of_isDomain hD h2 ((mem_domainFinset hD).mp hx)
    omega
  rw [sum_degIn_eq_twice_sub_one hT hD, Finset.sum_const, smul_eq_mul, mul_one,
    card_domainFinset] at hadd
  omega

/-- Upper bound in `\label{inequtau1}`: for any domain `D` (`|D| ≥ 2`) in a tree `T`,
`τ(D) ≤ |D| - 2`. -/
theorem tau_le_ncard_sub_two {T : SimpleGraph V} (hT : T.IsTree) {D : Set V}
    (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    tau T D ≤ D.ncard - 2 := by
  rw [tau_eq_sum_boundaryFinset hD, ← sum_degIn_sub_one_eq_ncard_sub_two hT hD h2]
  refine Finset.sum_le_sum_of_subset fun x hx ↦ ?_
  rw [mem_domainFinset]
  exact T.innerBoundary_subset D ((mem_boundaryFinset T hD).mp hx)

/-- Equality characterization in `\label{lem.tau-formula}`: for any domain `D` (`|D| ≥ 2`) in a
locally finite `d`-regular tree (`2 ≤ d`), `τ(D) = |D| - 2` if and only if `∂D = D`. -/
theorem tau_eq_ncard_sub_two_iff {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    tau T D = D.ncard - 2 ↔ T.innerBoundary D = D := by
  classical
  have hsub : boundaryFinset T hD ⊆ domainFinset hD := fun x hx ↦
    (mem_domainFinset hD).mpr (T.innerBoundary_subset D ((mem_boundaryFinset T hD).mp hx))
  have hsdiff := Finset.sum_sdiff (f := fun x ↦ degIn T D x - 1) hsub
  rw [← tau_eq_sum_boundaryFinset hD, sum_degIn_sub_one_eq_ncard_sub_two hT hD h2] at hsdiff
  constructor
  · intro heq
    have hrem : ∑ x ∈ domainFinset hD \ boundaryFinset T hD, (degIn T D x - 1) = 0 := by omega
    rw [Finset.sum_eq_zero_iff] at hrem
    refine Set.Subset.antisymm (T.innerBoundary_subset D) fun x hxD ↦ ?_
    by_contra hxB
    have hx_mem : x ∈ domainFinset hD \ boundaryFinset T hD :=
      Finset.mem_sdiff.mpr ⟨(mem_domainFinset hD).mpr hxD,
        fun h ↦ hxB ((mem_boundaryFinset T hD).mp h)⟩
    have hdeg := degIn_eq_of_notMem_innerBoundary_of_isRegularOfDegree hreg hxD hxB
    have hz := hrem x hx_mem
    omega
  · intro hbd
    have hfin_eq : boundaryFinset T hD = domainFinset hD := by
      ext x
      rw [mem_boundaryFinset, mem_domainFinset, hbd]
    rw [tau_eq_sum_boundaryFinset hD, hfin_eq, sum_degIn_sub_one_eq_ncard_sub_two hT hD h2]

end TauFormula

/-! ### 5. Optimality Criterion and Corollaries -/

section OptimalityCriterion

variable {V : Type*}

/-- **Theorem**: a domain `D` (`|D| ≥ 2`) in a
locally finite `d`-regular tree (`2 ≤ d`) is isoperimetrically optimal if and only if
`τ(D) ≤ d - 2`. -/
theorem isOptimalDomain_iff_tau_le {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard) :
    IsOptimalDomain T D ↔ tau T D ≤ d - 2 := by
  have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hbd2 : 2 ≤ (T.innerBoundary D).ncard := two_le_ncard_innerBoundary hT hreg hd hD h2
  set A : ℝ := (((d : ℝ) - 2) * D.ncard + 2) / ((d : ℝ) - 1)
  have hbd_eq : ((T.innerBoundary D).ncard : ℝ) = A + (tau T D : ℝ) / ((d : ℝ) - 1) := by
    have hnat : ((tau T D + (d - 2) * D.ncard + 2 : ℕ) : ℝ) =
        (((d - 1) * (T.innerBoundary D).ncard : ℕ) : ℝ) := by
      exact_mod_cast tau_formula_nat hT hreg hd hD h2
    push_cast [hd, show 1 ≤ d by omega] at hnat
    dsimp only [A]
    field_simp [hden.ne']
    linarith
  have htau_nonneg : (0 : ℝ) ≤ (tau T D : ℝ) / ((d : ℝ) - 1) := by positivity
  rw [isOptimalDomain_iff]
  simp only [hD, true_and]
  rw [innerIsoperimetricProfile_eq_ceil hT hreg hd h2, eq_comm,
    Nat.ceil_eq_iff (by omega : (T.innerBoundary D).ncard ≠ 0),
    Nat.cast_sub (by omega : 1 ≤ (T.innerBoundary D).ncard), Nat.cast_one]
  constructor
  · rintro ⟨hlt, _⟩
    have hlt' : (tau T D : ℝ) / ((d : ℝ) - 1) < 1 := by linarith
    rw [div_lt_one hden] at hlt'
    have hlt_nat : tau T D < d - 1 := by
      have hcast : ((tau T D : ℕ) : ℝ) < ((d - 1 : ℕ) : ℝ) := by
        rwa [Nat.cast_sub (by omega), Nat.cast_one]
      exact Nat.cast_lt.mp hcast
    omega
  · intro hle
    have hlt_r : (tau T D : ℝ) < (d : ℝ) - 1 := by
      have hlt_nat : tau T D < d - 1 := by omega
      have hcast : ((tau T D : ℕ) : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_lt.mpr hlt_nat
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have hdiv : (tau T D : ℝ) / ((d : ℝ) - 1) < 1 := (div_lt_one hden).mpr hlt_r
    exact ⟨by linarith, by linarith⟩

/-- **Corollary (`\label{CorcritereIsop}` (a))**: every domain `D` of size `|D| ≤ d` in a locally
finite `d`-regular tree (`2 ≤ d`) is optimal. -/
theorem isOptimalDomain_of_ncard_le {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (hle : D.ncard ≤ d) :
    IsOptimalDomain T D := by
  by_cases h1 : D.ncard = 1
  · exact isOptimalDomain_of_ncard_eq_one hT hreg hd hD h1
  · have h2 : 2 ≤ D.ncard := by have := hD.ncard_pos; omega
    rw [isOptimalDomain_iff_tau_le hT hreg hd hD h2]
    exact (tau_le_ncard_sub_two hT hD h2).trans (by omega)

/-- **Corollary (`\label{CorcritereIsop}` (b))**: every full domain in a locally finite
`d`-regular tree (`2 ≤ d`) is optimal. -/
theorem isOptimalDomain_of_isFullDomain {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hF : IsFullDomain T D) :
    IsOptimalDomain T D := by
  rw [isOptimalDomain_iff_tau_le hT hreg hd hF.isDomain hF.two_le_ncard,
    (tau_eq_zero_iff_isFullDomain hF.isDomain hF.two_le_ncard).mpr hF]
  exact Nat.zero_le _

/-- **Corollary (`\label{CorcritereIsop}` (c))**: every domain `D` (`|D| ≥ 2`) with
`|R(D)| = 1` in a locally finite `d`-regular tree (`2 ≤ d`) is optimal. -/
theorem isOptimalDomain_of_ncard_residualBoundary_eq_one {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hD : IsDomain T D) (h2 : 2 ≤ D.ncard)
    (hR : (residualBoundary T D).ncard = 1) :
    IsOptimalDomain T D := by
  rw [isOptimalDomain_iff_tau_le hT hreg hd hD h2, tau_eq_sum_residualBoundaryFinset hD h2]
  have hcard : (residualBoundaryFinset T hD).card = 1 := by
    rwa [card_residualBoundaryFinset]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard
  have hxR : x ∈ residualBoundary T D := by
    rw [← mem_residualBoundaryFinset hD, hx_eq]
    exact Finset.mem_singleton_self x
  have hlt := degIn_lt_of_mem_innerBoundary_of_isRegularOfDegree hreg
    (residualBoundary_subset_innerBoundary T D hxR)
  rw [hx_eq, Finset.sum_singleton]
  omega

/-- **Corollary (`\label{CorcritereIsop}` (d))**: every optimal domain `D` (`|D| ≥ 2`) in a
locally finite `d`-regular tree (`2 ≤ d`) satisfies `|R(D)| ≤ d - 2`. -/
theorem ncard_residualBoundary_le_of_isOptimalDomain {T : SimpleGraph V} [T.LocallyFinite]
    (hT : T.IsTree) {d : ℕ} (hreg : T.IsRegularOfDegree d) (hd : 2 ≤ d)
    {D : Set V} (hopt : IsOptimalDomain T D) (h2 : 2 ≤ D.ncard) :
    (residualBoundary T D).ncard ≤ d - 2 :=
  (ncard_residualBoundary_le_tau hopt.isDomain h2).trans
    ((isOptimalDomain_iff_tau_le hT hreg hd hopt.isDomain h2).mp hopt)

end OptimalityCriterion

end Papers.arxiv_2604_18769
