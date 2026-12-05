module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei ShuAng, "A Proof for Generalized
   Egalitarianism", arXiv:2610.40312 (v1), https://arxiv.org/abs/2610.40312v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_40312.DomainInversion
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuous Affine Representation on Convex Curve Domains and Dual Transport

This module formalizes the continuous mixture-space affine representation theorem on general convex
subsets of $C([0, 1])$ equipped with the relative uniform topology, transports a Lorenz preference
ordering to the inverse chart $Y$ via curve inversion, and establishes the primal and dual
continuous affine representatives together with their deficiency functionals and order equivalence
on the strictly increasing Lorenz domain $\mathcal{L}^\uparrow$. All theorems are proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_40312.IsCompletePreorderOn`,
  `Papers.arxiv_2610_40312.SatisfiesMixtureIndependenceOn`,
  `Papers.arxiv_2610_40312.SatisfiesClosedGraphOn`, and
  `Papers.arxiv_2610_40312.SatisfiesNontrivialityOn`: general mixture-space preference predicates
  on a subset $X \subset C([0, 1])$.
* `Papers.arxiv_2610_40312.exists_continuous_affine_rep_on_convex`: continuous nonconstant affine
  representation theorem for complete, transitive, mixture-independent, closed-graph, nontrivial
  preference relations on a convex subset $X \subset C([0, 1])$.
* `Papers.arxiv_2610_40312.exists_delta_of_continuousOn`: explicit uniform-norm
  $\varepsilon$-$\delta$ characterization of relative uniform continuity on $X \subset C([0, 1])$.
* `Papers.arxiv_2610_40312.dualTransportRel`: the transported preference relation $\succsim_Y$ on
  the inverse chart $Y$ defined by $F \succsim_Y G \iff F^{-1} \succsim G^{-1}$.
* `Papers.arxiv_2610_40312.AffineReps` and `Papers.arxiv_2610_40312.nonempty_affineReps`:
  paired continuous nonconstant affine representatives $(U, W_Y)$ on $\mathcal{L}$ and $Y$, and
  their existence for every Lorenz preference relation.
* `Papers.arxiv_2610_40312.primalDualRep`, `Papers.arxiv_2610_40312.primalDeficiency`, and
  `Papers.arxiv_2610_40312.dualDeficiency`: the pullback dual representative
  $W(L) = W_Y(L^{-1})$ and the deficiency functionals $D_U(L) = U(E) - U(L)$ and
  $D_W(L) = W(E) - W(L)$, together with continuity, dual-mixture affinity, nonnegativity, and
  common-domain order compatibility.

## Source correspondence

* Subsection 3.1 (`\label{subsec:affine-setup}`, lines 979–995):
  `IsCompletePreorderOn`, `SatisfiesMixtureIndependenceOn`, `SatisfiesClosedGraphOn`,
  `SatisfiesNontrivialityOn`, `exists_continuous_affine_rep_on_convex`.
* Subsection 3.1 (`\label{subsec:affine-setup}`, lines 996–1038): `dualTransportRel`,
  `isCompletePreorderOn_dualTransportRel`, `satisfiesMixtureIndependenceOn_dualTransportRel`,
  `satisfiesClosedGraphOn_dualTransportRel`, `satisfiesNontrivialityOn_dualTransportRel`,
  `AffineReps`, `nonempty_affineReps`, `exists_delta_of_continuousOn`.
* Subsection 3.1 (`\label{subsec:affine-setup}`, lines 1040–1074): `primalDualRep`,
  `primalDeficiency`, `dualDeficiency`,
  `continuousOn_primalDualRep_strictLorenzDomain`, `primalDualRep_dualMixture`,
  `primalDeficiency_nonneg`, `dualDeficiency_nonneg`,
  `primalDeficiency_eq_iff_dualDeficiency_eq`, `primalDeficiency_lt_iff_dualDeficiency_lt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_40312

open scoped unitInterval Topology

/-! ### 1. General Mixture-Space Preference Predicates on Subsets of $C([0, 1])$ -/

/-- Completeness and transitivity of a binary relation $r$ on a subset $X \subset C([0, 1])$. -/
def IsCompletePreorderOn (X : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  (∀ ⦃x y : C(unitInterval, ℝ)⦄, x ∈ X → y ∈ X → r x y ∨ r y x) ∧
    (∀ ⦃x y z : C(unitInterval, ℝ)⦄, x ∈ X → y ∈ X → z ∈ X → r x y → r y z → r x z)

theorem isCompletePreorderOn_def (X : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    IsCompletePreorderOn X r ↔
      (∀ ⦃x y : C(unitInterval, ℝ)⦄, x ∈ X → y ∈ X → r x y ∨ r y x) ∧
        (∀ ⦃x y z : C(unitInterval, ℝ)⦄, x ∈ X → y ∈ X → z ∈ X → r x y → r y z → r x z) := Iff.rfl

@[simp, grind =]
theorem isCompletePreorderOn_lorenzDomain_iff
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    IsCompletePreorderOn LorenzDomain r ↔ IsCompletePreorderOnLorenz r := Iff.rfl

/-- Mixture independence of $r$ on $X \subset C([0, 1])$: for all $x, y, z \in X$ and
$\lambda \in (0, 1)$, $r(x, y) \iff r(\lambda x + (1 - \lambda)z, \lambda y + (1 - \lambda)z)$. -/
def SatisfiesMixtureIndependenceOn (X : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  ∀ ⦃x y z : C(unitInterval, ℝ)⦄, x ∈ X → y ∈ X → z ∈ X →
    ∀ ⦃l : ℝ⦄, l ∈ Set.Ioo (0 : ℝ) 1 → (r x y ↔ r (primalMixture l x z) (primalMixture l y z))

theorem satisfiesMixtureIndependenceOn_def (X : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    SatisfiesMixtureIndependenceOn X r ↔
      ∀ ⦃x y z : C(unitInterval, ℝ)⦄, x ∈ X → y ∈ X → z ∈ X →
        ∀ ⦃l : ℝ⦄, l ∈ Set.Ioo (0 : ℝ) 1 →
          (r x y ↔ r (primalMixture l x z) (primalMixture l y z)) := Iff.rfl

@[simp, grind =]
theorem satisfiesMixtureIndependenceOn_lorenzDomain_iff
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    SatisfiesMixtureIndependenceOn LorenzDomain r ↔ SatisfiesPrimalIndependence r := Iff.rfl

/-- Closed-graph continuity of $r$ on $X \subset C([0, 1])$ in the product of the relative uniform
topologies. -/
def SatisfiesClosedGraphOn (X : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  IsClosed {p : X × X | r p.1.1 p.2.1}

theorem satisfiesClosedGraphOn_def (X : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    SatisfiesClosedGraphOn X r ↔ IsClosed {p : X × X | r p.1.1 p.2.1} := Iff.rfl

@[simp, grind =]
theorem satisfiesClosedGraphOn_lorenzDomain_iff
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    SatisfiesClosedGraphOn LorenzDomain r ↔ SatisfiesUniformContinuity r := Iff.rfl

/-- Nontriviality of $r$ on $X \subset C([0, 1])$: existence of $x, y \in X$ with $x \succ y$. -/
def SatisfiesNontrivialityOn (X : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) : Prop :=
  ∃ x ∈ X, ∃ y ∈ X, StrictRel r x y

theorem satisfiesNontrivialityOn_def (X : Set C(unitInterval, ℝ))
    (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) :
    SatisfiesNontrivialityOn X r ↔ ∃ x ∈ X, ∃ y ∈ X, StrictRel r x y := Iff.rfl

/-! ### 2. Mixture Algebra and Elementary Mixture-Space Lemmas -/

/-- A convex set $X \subset C([0, 1])$ is closed under `primalMixture` for weights in $[0, 1]$. -/
theorem primalMixture_mem_of_convex {X : Set C(unitInterval, ℝ)} (hX : Convex ℝ X)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) {x y : C(unitInterval, ℝ)} (hx : x ∈ X) (hy : y ∈ X) :
    primalMixture l x y ∈ X :=
  hX hx hy hl.1 (sub_nonneg.mpr hl.2) (add_sub_cancel l 1)

theorem primalMixture_comm (l : ℝ) (x y : C(unitInterval, ℝ)) :
    primalMixture l x y = primalMixture (1 - l) y x := by
  ext t; simp only [primalMixture_apply]; ring

theorem primalMixture_primalMixture_left (a b : ℝ) (x y : C(unitInterval, ℝ)) :
    primalMixture a (primalMixture b x y) y = primalMixture (a * b) x y := by
  ext t; simp only [primalMixture_apply]; ring

theorem primalMixture_seg (l s t : ℝ) (x y : C(unitInterval, ℝ)) :
    primalMixture l (primalMixture s x y) (primalMixture t x y) =
      primalMixture (l * s + (1 - l) * t) x y := by
  ext u; simp only [primalMixture_apply]; ring

theorem primalMixture_distrib_right (ε l : ℝ) (x₁ x₂ z : C(unitInterval, ℝ)) :
    primalMixture ε (primalMixture l x₁ x₂) z =
      primalMixture l (primalMixture ε x₁ z) (primalMixture ε x₂ z) := by
  ext u; simp only [primalMixture_apply]; ring

private theorem continuous_primalMixture_param (x y : C(unitInterval, ℝ)) :
    Continuous fun t : ℝ ↦ primalMixture t x y := by
  simp_rw [primalMixture_def]
  exact (continuous_id.smul continuous_const).add
    ((continuous_const.sub continuous_id).smul continuous_const)

section MixtureHelpers

variable {X : Set C(unitInterval, ℝ)} {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}

private theorem IsCompletePreorderOn.refl (hPre : IsCompletePreorderOn X r)
    {x : C(unitInterval, ℝ)} (hx : x ∈ X) : r x x := by
  rcases hPre.1 hx hx with h | h <;> exact h

private theorem IsCompletePreorderOn.not_rel_iff_strictRel (hPre : IsCompletePreorderOn X r)
    {x y : C(unitInterval, ℝ)} (hx : x ∈ X) (hy : y ∈ X) : ¬r x y ↔ StrictRel r y x := by
  refine ⟨fun hnot ↦ ?_, fun h ↦ h.2⟩
  rcases hPre.1 hx hy with hxy | hyx
  · exact absurd hxy hnot
  · exact ⟨hyx, hnot⟩

private theorem IsCompletePreorderOn.indiffRel_symm {x y : C(unitInterval, ℝ)}
    (h : IndiffRel r x y) : IndiffRel r y x := ⟨h.2, h.1⟩

private theorem IsCompletePreorderOn.indiffRel_trans (hPre : IsCompletePreorderOn X r)
    {x y z : C(unitInterval, ℝ)} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    (hxy : IndiffRel r x y) (hyz : IndiffRel r y z) : IndiffRel r x z :=
  ⟨hPre.2 hx hy hz hxy.1 hyz.1, hPre.2 hz hy hx hyz.2 hxy.2⟩

private theorem strictRel_primalMixture_iff (hInd : SatisfiesMixtureIndependenceOn X r)
    {x y z : C(unitInterval, ℝ)} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X)
    {l : ℝ} (hl : l ∈ Set.Ioo (0 : ℝ) 1) :
    StrictRel r x y ↔ StrictRel r (primalMixture l x z) (primalMixture l y z) := by
  rw [strictRel_iff, strictRel_iff, hInd hx hy hz hl, hInd hy hx hz hl]

private theorem indiffRel_primalMixture_right (hPre : IsCompletePreorderOn X r)
    (hInd : SatisfiesMixtureIndependenceOn X r) {x y z : C(unitInterval, ℝ)}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hxy : IndiffRel r x y) : IndiffRel r (primalMixture l x z) (primalMixture l y z) := by
  rcases eq_or_lt_of_le hl.1 with rfl | hl0
  · simp only [primalMixture_zero]; exact ⟨hPre.refl hz, hPre.refl hz⟩
  · rcases eq_or_lt_of_le hl.2 with rfl | hl1
    · simpa using hxy
    · exact ⟨(hInd hx hy hz ⟨hl0, hl1⟩).mp hxy.1, (hInd hy hx hz ⟨hl0, hl1⟩).mp hxy.2⟩

private theorem indiffRel_primalMixture_left (hPre : IsCompletePreorderOn X r)
    (hInd : SatisfiesMixtureIndependenceOn X r) {x y z : C(unitInterval, ℝ)}
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    (hyz : IndiffRel r y z) : IndiffRel r (primalMixture l x y) (primalMixture l x z) := by
  rw [primalMixture_comm l x y, primalMixture_comm l x z]
  exact indiffRel_primalMixture_right hPre hInd hy hz hx
    ⟨sub_nonneg.mpr hl.2, sub_le_self 1 hl.1⟩ hyz

private theorem rel_primalMixture_of_rel (hX : Convex ℝ X) (hPre : IsCompletePreorderOn X r)
    (hInd : SatisfiesMixtureIndependenceOn X r) {x₁ x₂ y₁ y₂ : C(unitInterval, ℝ)}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hy₁ : y₁ ∈ X) (hy₂ : y₂ ∈ X)
    {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1) (h₁ : r x₁ y₁) (h₂ : r x₂ y₂) :
    r (primalMixture l x₁ x₂) (primalMixture l y₁ y₂) := by
  rcases eq_or_lt_of_le hl.1 with rfl | hl0
  · simpa using h₂
  · rcases eq_or_lt_of_le hl.2 with rfl | hl1
    · simpa using h₁
    · have h_step1 : r (primalMixture l x₁ x₂) (primalMixture l y₁ x₂) :=
        (hInd hx₁ hy₁ hx₂ ⟨hl0, hl1⟩).mp h₁
      have hl' : 1 - l ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hl1, sub_lt_self 1 hl0⟩
      have h_step2 : r (primalMixture l y₁ x₂) (primalMixture l y₁ y₂) := by
        rw [primalMixture_comm l y₁ x₂, primalMixture_comm l y₁ y₂]
        exact (hInd hx₂ hy₂ hy₁ hl').mp h₂
      exact hPre.2 (primalMixture_mem_of_convex hX hl hx₁ hx₂)
        (primalMixture_mem_of_convex hX hl hy₁ hx₂)
        (primalMixture_mem_of_convex hX hl hy₁ hy₂) h_step1 h_step2

private theorem strictRel_primalMixture_of_lt (hX : Convex ℝ X)
    (hInd : SatisfiesMixtureIndependenceOn X r) {x y : C(unitInterval, ℝ)}
    (hx : x ∈ X) (hy : y ∈ X) (hxy : StrictRel r x y)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    StrictRel r (primalMixture b x y) (primalMixture a x y) := by
  have h_top : ∀ {u v : C(unitInterval, ℝ)}, u ∈ X → v ∈ X → StrictRel r u v →
      ∀ {c : ℝ}, c ∈ Set.Ioo (0 : ℝ) 1 → StrictRel r u (primalMixture c u v) := by
    intro u v hu hv huv c hc
    have hc' : 1 - c ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hc.2, sub_lt_self 1 hc.1⟩
    have h := (strictRel_primalMixture_iff hInd hu hv hu hc').mp huv
    rwa [primalMixture_self, ← primalMixture_comm c u v] at h
  have hb_y : StrictRel r (primalMixture b x y) y := by
    rcases eq_or_lt_of_le hb with rfl | hb1
    · simpa using hxy
    · have h := (strictRel_primalMixture_iff hInd hx hy hy ⟨lt_of_le_of_lt ha hab, hb1⟩).mp hxy
      rwa [primalMixture_self] at h
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simpa using hb_y
  · have hb_pos : 0 < b := lt_trans ha_pos hab
    have hc_mem : a / b ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos ha_pos hb_pos, (div_lt_one hb_pos).mpr hab⟩
    have h := h_top (primalMixture_mem_of_convex hX ⟨hb_pos.le, hb⟩ hx hy) hy hb_y hc_mem
    rwa [primalMixture_primalMixture_left, div_mul_cancel₀ a hb_pos.ne'] at h

private theorem seg_rel_iff_le (hX : Convex ℝ X) (hPre : IsCompletePreorderOn X r)
    (hInd : SatisfiesMixtureIndependenceOn X r) {x_pos x_neg : C(unitInterval, ℝ)}
    (hx_pos : x_pos ∈ X) (hx_neg : x_neg ∈ X) (hstrict : StrictRel r x_pos x_neg)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    r (primalMixture t x_pos x_neg) (primalMixture s x_pos x_neg) ↔ s ≤ t := by
  refine ⟨fun hrel ↦ ?_, fun hst ↦ ?_⟩
  · by_contra hlt; push Not at hlt
    exact (strictRel_primalMixture_of_lt hX hInd hx_pos hx_neg hstrict ht.1 hlt hs.2).2 hrel
  · rcases eq_or_lt_of_le hst with rfl | hlt
    · exact hPre.refl (primalMixture_mem_of_convex hX hs hx_pos hx_neg)
    · exact (strictRel_primalMixture_of_lt hX hInd hx_pos hx_neg hstrict hs.1 hlt ht.2).1

private theorem seg_indiffRel_iff_eq (hX : Convex ℝ X) (hPre : IsCompletePreorderOn X r)
    (hInd : SatisfiesMixtureIndependenceOn X r) {x_pos x_neg : C(unitInterval, ℝ)}
    (hx_pos : x_pos ∈ X) (hx_neg : x_neg ∈ X) (hstrict : StrictRel r x_pos x_neg)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IndiffRel r (primalMixture s x_pos x_neg) (primalMixture t x_pos x_neg) ↔ s = t := by
  rw [indiffRel_iff, seg_rel_iff_le hX hPre hInd hx_pos hx_neg hstrict ht hs,
    seg_rel_iff_le hX hPre hInd hx_pos hx_neg hstrict hs ht]
  exact ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-! ### 3. Connectedness Calibration and Continuous Affine Representation on Convex Sets -/

private theorem existsUnique_seg_calibration (hX : Convex ℝ X) (hPre : IsCompletePreorderOn X r)
    (hInd : SatisfiesMixtureIndependenceOn X r) (hClosed : SatisfiesClosedGraphOn X r)
    {x_pos x_neg y : C(unitInterval, ℝ)} (hx_pos : x_pos ∈ X) (hx_neg : x_neg ∈ X) (hy : y ∈ X)
    (hstrict : StrictRel r x_pos x_neg) (hy_top : r x_pos y) (hy_bot : r y x_neg) :
    ∃! t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ IndiffRel r y (primalMixture t x_pos x_neg) := by
  let segSub : unitInterval → X := fun t ↦
    ⟨primalMixture (t : ℝ) x_pos x_neg, primalMixture_mem_of_convex hX t.2 hx_pos hx_neg⟩
  have hseg_cont : Continuous segSub :=
    ((continuous_primalMixture_param x_pos x_neg).comp continuous_subtype_val).subtype_mk _
  let ySub : X := ⟨y, hy⟩
  let A_I : Set unitInterval := {t : unitInterval | r (primalMixture (t : ℝ) x_pos x_neg) y}
  let B_I : Set unitInterval := {t : unitInterval | r y (primalMixture (t : ℝ) x_pos x_neg)}
  have hA_closed : IsClosed A_I :=
    hClosed.preimage (f := fun t : unitInterval ↦ (segSub t, ySub))
      (hseg_cont.prodMk continuous_const)
  have hB_closed : IsClosed B_I :=
    hClosed.preimage (f := fun t : unitInterval ↦ (ySub, segSub t))
      (continuous_const.prodMk hseg_cont)
  have h1_mem_A : (1 : unitInterval) ∈ A_I := by
    change r (primalMixture 1 x_pos x_neg) y; simpa using hy_top
  have h0_mem_B : (0 : unitInterval) ∈ B_I := by
    change r y (primalMixture 0 x_pos x_neg); simpa using hy_bot
  have hAB_nonempty : (A_I ∩ B_I).Nonempty := by
    by_contra hEmpty
    have hcover : (Set.univ : Set unitInterval) ⊆ B_Iᶜ ∪ A_Iᶜ := by
      intro t _; by_contra ht
      have htB : t ∈ B_I := by by_contra hnotB; exact ht (Or.inl hnotB)
      have htA : t ∈ A_I := by by_contra hnotA; exact ht (Or.inr hnotA)
      exact hEmpty ⟨t, htA, htB⟩
    have hU_ne : (Set.univ ∩ B_Iᶜ).Nonempty := ⟨1, trivial, fun h1B ↦ hEmpty ⟨1, h1_mem_A, h1B⟩⟩
    have hV_ne : (Set.univ ∩ A_Iᶜ).Nonempty := ⟨0, trivial, fun h0A ↦ hEmpty ⟨0, h0A, h0_mem_B⟩⟩
    have hPreconn : IsPreconnected (Set.univ : Set unitInterval) :=
      (Subtype.preconnectedSpace
        (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1)).isPreconnected).isPreconnected_univ
    obtain ⟨t, -, htU, htV⟩ :=
      hPreconn B_Iᶜ A_Iᶜ hB_closed.isOpen_compl hA_closed.isOpen_compl hcover hU_ne hV_ne
    rcases hPre.1 (segSub t).2 hy with htA | htB
    · exact htV htA
    · exact htU htB
  obtain ⟨t₀, ht₀A, ht₀B⟩ := hAB_nonempty
  refine ⟨(t₀ : ℝ), ⟨t₀.2, ht₀B, ht₀A⟩, fun t₁ ⟨ht₁_mem, ht₁_ind⟩ ↦ ?_⟩
  have h_ind_seg : IndiffRel r (primalMixture t₁ x_pos x_neg)
      (primalMixture (t₀ : ℝ) x_pos x_neg) :=
    hPre.indiffRel_trans (primalMixture_mem_of_convex hX ht₁_mem hx_pos hx_neg) hy
      (segSub t₀).2 (IsCompletePreorderOn.indiffRel_symm ht₁_ind) ⟨ht₀B, ht₀A⟩
  exact (seg_indiffRel_iff_eq hX hPre hInd hx_pos hx_neg hstrict ht₁_mem t₀.2).mp h_ind_seg

private theorem isOpen_not_rel_right (hClosed : SatisfiesClosedGraphOn X r)
    {α : Type*} [TopologicalSpace α] {f : α → X} (hf : Continuous f) (y : X) :
    IsOpen {a : α | ¬r (f a).1 y.1} :=
  (hClosed.preimage (f := fun a : α ↦ (f a, y)) (hf.prodMk continuous_const)).isOpen_compl

private theorem isOpen_not_rel_left (hClosed : SatisfiesClosedGraphOn X r)
    {α : Type*} [TopologicalSpace α] {f : α → X} (hf : Continuous f) (y : X) :
    IsOpen {a : α | ¬r y.1 (f a).1} :=
  (hClosed.preimage (f := fun a : α ↦ (y, f a)) (continuous_const.prodMk hf)).isOpen_compl

private theorem exists_good_contraction (hX : Convex ℝ X) (hPre : IsCompletePreorderOn X r)
    (hInd : SatisfiesMixtureIndependenceOn X r) (hClosed : SatisfiesClosedGraphOn X r)
    {x_pos x_neg x : C(unitInterval, ℝ)} (hx_pos : x_pos ∈ X) (hx_neg : x_neg ∈ X) (hx : x ∈ X)
    (hstrict : StrictRel r x_pos x_neg) :
    let x₀ := primalMixture (1 / 2) x_pos x_neg
    ∃ ε ∈ Set.Ioo (0 : ℝ) 1,
      r x_pos (primalMixture ε x x₀) ∧ r (primalMixture ε x x₀) x_neg := by
  intro x₀
  have hx₀ : x₀ ∈ X := primalMixture_mem_of_convex hX ⟨by norm_num, by norm_num⟩ hx_pos hx_neg
  have h_pos_x₀ : StrictRel r x_pos x₀ := by
    simpa [x₀] using strictRel_primalMixture_of_lt hX hInd hx_pos hx_neg hstrict
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) le_rfl
  have h_x₀_neg : StrictRel r x₀ x_neg := by
    simpa [x₀] using strictRel_primalMixture_of_lt hX hInd hx_pos hx_neg hstrict
      le_rfl (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  let raySub : unitInterval → X := fun t ↦
    ⟨primalMixture (t : ℝ) x x₀, primalMixture_mem_of_convex hX t.2 hx hx₀⟩
  have hray_cont : Continuous raySub :=
    ((continuous_primalMixture_param x x₀).comp continuous_subtype_val).subtype_mk _
  have hU₁_open : IsOpen {t : unitInterval | ¬r (raySub t).1 x_pos} :=
    isOpen_not_rel_right hClosed hray_cont ⟨x_pos, hx_pos⟩
  have hU₂_open : IsOpen {t : unitInterval | ¬r x_neg (raySub t).1} :=
    isOpen_not_rel_left hClosed hray_cont ⟨x_neg, hx_neg⟩
  have h0_mem : (0 : unitInterval) ∈
      {t : unitInterval | ¬r (raySub t).1 x_pos} ∩ {t : unitInterval | ¬r x_neg (raySub t).1} :=
    ⟨by change ¬r (primalMixture 0 x x₀) x_pos; simpa using h_pos_x₀.2,
     by change ¬r x_neg (primalMixture 0 x x₀); simpa using h_x₀_neg.2⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp ((hU₁_open.inter hU₂_open).mem_nhds h0_mem)
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (by norm_num)
  have hε_lt_one : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hε_dist : dist (⟨ε, ⟨hε_pos.le, hε_lt_one.le⟩⟩ : unitInterval) (0 : unitInterval) < δ := by
    change |ε - 0| < δ; rw [sub_zero, abs_of_pos hε_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  obtain ⟨hε₁, hε₂⟩ := hδ_ball hε_dist
  have h_mem_mix : primalMixture ε x x₀ ∈ X :=
    primalMixture_mem_of_convex hX ⟨hε_pos.le, hε_lt_one.le⟩ hx hx₀
  exact ⟨ε, ⟨hε_pos, hε_lt_one⟩,
    ((hPre.not_rel_iff_strictRel h_mem_mix hx_pos).mp hε₁).1,
    ((hPre.not_rel_iff_strictRel hx_neg h_mem_mix).mp hε₂).1⟩

private theorem exists_weight_mul_lt {d η : ℝ} (hd : 0 < d) (hη : 0 < η) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1, 0 < t * d ∧ t * d < η := by
  let t : ℝ := min (1 / 2) (η / (2 * d))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hη (by positivity))
  refine ⟨t, ⟨ht_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩, mul_pos ht_pos hd, ?_⟩
  have hle : t * d ≤ (η / (2 * d)) * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
  have hcancel : (η / (2 * d)) * d = η / 2 := by field_simp [hd.ne']
  linarith

private theorem continuousOn_of_representsOn_isAffineOn (hX : Convex ℝ X)
    (hClosed : SatisfiesClosedGraphOn X r) {V : C(unitInterval, ℝ) → ℝ}
    (hRep : RepresentsOn X r V) (hAff : IsAffineOn X V) : ContinuousOn V X := by
  rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
  intro xSub η hη
  let x := xSub.1; have hx : x ∈ X := xSub.2
  have h_upper : ∃ O_high : Set X, IsOpen O_high ∧ xSub ∈ O_high ∧
      ∀ z ∈ O_high, V z.1 < V x + η := by
    by_cases h_above : ∃ w ∈ X, V x < V w
    · obtain ⟨w, hw, hxw⟩ := h_above
      obtain ⟨t, ht, ht_pos, ht_lt⟩ := exists_weight_mul_lt (sub_pos.mpr hxw) hη
      let y_high := primalMixture t w x
      have hy_high : y_high ∈ X := primalMixture_mem_of_convex hX ⟨ht.1.le, ht.2.le⟩ hw hx
      have hVy : V y_high = V x + t * (V w - V x) := by
        rw [hAff hw hx ⟨ht.1.le, ht.2.le⟩]; ring
      refine ⟨{z : X | ¬r z.1 y_high},
        isOpen_not_rel_right hClosed continuous_id ⟨y_high, hy_high⟩,
        fun hxy ↦ not_le_of_gt (by linarith) ((hRep hx hy_high).mp hxy), fun z hz ↦ ?_⟩
      linarith [lt_of_not_ge fun hle : V y_high ≤ V z.1 ↦ hz ((hRep z.2 hy_high).mpr hle)]
    · push Not at h_above
      exact ⟨Set.univ, isOpen_univ, trivial,
        fun z _ ↦ lt_of_le_of_lt (h_above z.1 z.2) (by linarith)⟩
  have h_lower : ∃ O_low : Set X, IsOpen O_low ∧ xSub ∈ O_low ∧
      ∀ z ∈ O_low, V x - η < V z.1 := by
    by_cases h_below : ∃ w ∈ X, V w < V x
    · obtain ⟨w, hw, hwx⟩ := h_below
      obtain ⟨t, ht, ht_pos, ht_lt⟩ := exists_weight_mul_lt (sub_pos.mpr hwx) hη
      let y_low := primalMixture t w x
      have hy_low : y_low ∈ X := primalMixture_mem_of_convex hX ⟨ht.1.le, ht.2.le⟩ hw hx
      have hVy : V y_low = V x - t * (V x - V w) := by
        rw [hAff hw hx ⟨ht.1.le, ht.2.le⟩]; ring
      refine ⟨{z : X | ¬r y_low z.1},
        isOpen_not_rel_left hClosed continuous_id ⟨y_low, hy_low⟩,
        fun hyx ↦ not_le_of_gt (by linarith) ((hRep hy_low hx).mp hyx), fun z hz ↦ ?_⟩
      linarith [lt_of_not_ge fun hle : V z.1 ≤ V y_low ↦ hz ((hRep hy_low z.2).mpr hle)]
    · push Not at h_below
      exact ⟨Set.univ, isOpen_univ, trivial,
        fun z _ ↦ lt_of_lt_of_le (by linarith) (h_below z.1 z.2)⟩
  obtain ⟨O_high, hO_high_open, hx_high, h_high_bound⟩ := h_upper
  obtain ⟨O_low, hO_low_open, hx_low, h_low_bound⟩ := h_lower
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.mem_nhds_iff.mp ((hO_low_open.inter hO_high_open).mem_nhds ⟨hx_low, hx_high⟩)
  refine ⟨δ, hδ_pos, fun zSub hz_dist ↦ ?_⟩
  obtain ⟨hz_low, hz_high⟩ := hδ_ball hz_dist
  change dist (V zSub.1) (V x) < η; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [h_low_bound zSub hz_low], by linarith [h_high_bound zSub hz_high]⟩

end MixtureHelpers

/-- Continuous mixture-space affine representation theorem on convex subsets of $C([0, 1])$:
if $X \subset C([0, 1])$ is convex and $r$ is a complete, transitive, mixture-independent,
closed-graph, nontrivial preference relation on $X$, then there exists a nonconstant function
$V : C([0, 1]) \to \mathbb{R}$ that represents $r$ on $X$, is affine on $X$, and is continuous on
$X$ in the relative uniform topology. -/
theorem exists_continuous_affine_rep_on_convex {X : Set C(unitInterval, ℝ)} (hX : Convex ℝ X)
    {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}
    (hPre : IsCompletePreorderOn X r) (hInd : SatisfiesMixtureIndependenceOn X r)
    (hClosed : SatisfiesClosedGraphOn X r) (hNontriv : SatisfiesNontrivialityOn X r) :
    ∃ V : C(unitInterval, ℝ) → ℝ,
      RepresentsOn X r V ∧ IsAffineOn X V ∧ ContinuousOn V X ∧
        (∃ x y, x ∈ X ∧ y ∈ X ∧ V x ≠ V y) := by
  classical
  obtain ⟨x_pos, hx_pos, x_neg, hx_neg, hstrict⟩ := hNontriv
  let seg : ℝ → C(unitInterval, ℝ) := fun t ↦ primalMixture t x_pos x_neg
  let x₀ : C(unitInterval, ℝ) := seg (1 / 2)
  have hx₀ : x₀ ∈ X := primalMixture_mem_of_convex hX ⟨by norm_num, by norm_num⟩ hx_pos hx_neg
  let I₀ : Set C(unitInterval, ℝ) := {y ∈ X | r x_pos y ∧ r y x_neg}
  have hI₀_convex : ∀ {l : ℝ}, l ∈ Set.Icc (0 : ℝ) 1 →
      ∀ {y₁ y₂ : C(unitInterval, ℝ)}, y₁ ∈ I₀ → y₂ ∈ I₀ → primalMixture l y₁ y₂ ∈ I₀ := by
    intro l hl y₁ y₂ hy₁ hy₂
    refine ⟨primalMixture_mem_of_convex hX hl hy₁.1 hy₂.1, ?_, ?_⟩
    · have h := rel_primalMixture_of_rel hX hPre hInd hx_pos hx_pos hy₁.1 hy₂.1 hl hy₁.2.1 hy₂.2.1
      rwa [primalMixture_self] at h
    · have h := rel_primalMixture_of_rel hX hPre hInd hy₁.1 hy₂.1 hx_neg hx_neg hl hy₁.2.2 hy₂.2.2
      rwa [primalMixture_self] at h
  have hseg_mem_I₀ : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → seg t ∈ I₀ := fun ht ↦
    ⟨primalMixture_mem_of_convex hX ht hx_pos hx_neg,
     by simpa [seg] using (seg_rel_iff_le hX hPre hInd hx_pos hx_neg hstrict
       ht ⟨zero_le_one, le_rfl⟩).mpr ht.2,
     by simpa [seg] using (seg_rel_iff_le hX hPre hInd hx_pos hx_neg hstrict
       ⟨le_rfl, zero_le_one⟩ ht).mpr ht.1⟩
  have hx₀_I₀ : x₀ ∈ I₀ := hseg_mem_I₀ ⟨by norm_num, by norm_num⟩
  have hu₀_ex : ∀ y : C(unitInterval, ℝ), y ∈ I₀ →
      ∃! t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 ∧ IndiffRel r y (seg t) :=
    fun y hy ↦ existsUnique_seg_calibration hX hPre hInd hClosed
      hx_pos hx_neg hy.1 hstrict hy.2.1 hy.2.2
  let u₀ : C(unitInterval, ℝ) → ℝ := fun y ↦
    if hy : y ∈ I₀ then (hu₀_ex y hy).exists.choose else 0
  have hu₀_spec : ∀ {y : C(unitInterval, ℝ)} (hy : y ∈ I₀),
      u₀ y ∈ Set.Icc (0 : ℝ) 1 ∧ IndiffRel r y (seg (u₀ y)) := by
    intro y hy
    have heq : u₀ y = (hu₀_ex y hy).exists.choose := dite_eq_left hy
    exact heq ▸ (hu₀_ex y hy).exists.choose_spec
  have hu₀_unique : ∀ {y : C(unitInterval, ℝ)} (hy : y ∈ I₀) {t : ℝ},
      t ∈ Set.Icc (0 : ℝ) 1 → IndiffRel r y (seg t) → u₀ y = t :=
    fun hy _ ht hind ↦ (hu₀_ex _ hy).unique (hu₀_spec hy) ⟨ht, hind⟩
  have hu₀_seg : ∀ {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1), u₀ (seg t) = t := fun ht ↦
    hu₀_unique (hseg_mem_I₀ ht) ht ⟨hPre.refl (hseg_mem_I₀ ht).1, hPre.refl (hseg_mem_I₀ ht).1⟩
  have hu₀_x₀ : u₀ x₀ = 1 / 2 := hu₀_seg ⟨by norm_num, by norm_num⟩
  have hu₀_affine : IsAffineOn I₀ u₀ := by
    intro y₁ y₂ hy₁ hy₂ l hl
    obtain ⟨ht₁, hind₁⟩ := hu₀_spec hy₁; obtain ⟨ht₂, hind₂⟩ := hu₀_spec hy₂
    have h_step1 := indiffRel_primalMixture_right hPre hInd hy₁.1 (hseg_mem_I₀ ht₁).1 hy₂.1 hl hind₁
    have h_step2 := indiffRel_primalMixture_left hPre hInd
      (hseg_mem_I₀ ht₁).1 hy₂.1 (hseg_mem_I₀ ht₂).1 hl hind₂
    have h_comb_mem : l * u₀ y₁ + (1 - l) * u₀ y₂ ∈ Set.Icc (0 : ℝ) 1 :=
      (convex_Icc (0 : ℝ) 1) ht₁ ht₂ hl.1 (sub_nonneg.mpr hl.2) (add_sub_cancel l 1)
    have h_seg_eq : primalMixture l (seg (u₀ y₁)) (seg (u₀ y₂)) =
        seg (l * u₀ y₁ + (1 - l) * u₀ y₂) := primalMixture_seg l (u₀ y₁) (u₀ y₂) x_pos x_neg
    have h_ind_total : IndiffRel r (primalMixture l y₁ y₂) (seg (l * u₀ y₁ + (1 - l) * u₀ y₂)) := by
      rw [← h_seg_eq]
      exact hPre.indiffRel_trans (hI₀_convex hl hy₁ hy₂).1
        (primalMixture_mem_of_convex hX hl (hseg_mem_I₀ ht₁).1 hy₂.1)
        (h_seg_eq ▸ (hseg_mem_I₀ h_comb_mem).1) h_step1 h_step2
    exact hu₀_unique (hI₀_convex hl hy₁ hy₂) h_comb_mem h_ind_total
  have hu₀_rep : RepresentsOn I₀ r u₀ := by
    intro y₁ y₂ hy₁ hy₂
    obtain ⟨ht₁, hind₁⟩ := hu₀_spec hy₁; obtain ⟨ht₂, hind₂⟩ := hu₀_spec hy₂
    have h₁_mem : seg (u₀ y₁) ∈ X := (hseg_mem_I₀ ht₁).1
    have h₂_mem : seg (u₀ y₂) ∈ X := (hseg_mem_I₀ ht₂).1
    have hiff : r y₁ y₂ ↔ r (seg (u₀ y₁)) (seg (u₀ y₂)) :=
      ⟨fun h ↦ hPre.2 h₁_mem hy₁.1 h₂_mem hind₁.2 (hPre.2 hy₁.1 hy₂.1 h₂_mem h hind₂.1),
       fun h ↦ hPre.2 hy₁.1 h₁_mem hy₂.1 hind₁.1 (hPre.2 h₁_mem h₂_mem hy₂.1 h hind₂.2)⟩
    exact hiff.trans (seg_rel_iff_le hX hPre hInd hx_pos hx_neg hstrict ht₂ ht₁)
  let IsGoodScale : C(unitInterval, ℝ) → ℝ → Prop := fun x ε ↦
    ε ∈ Set.Ioo (0 : ℝ) 1 ∧ primalMixture ε x x₀ ∈ I₀
  have hGood_exists : ∀ {x : C(unitInterval, ℝ)}, x ∈ X → ∃ ε : ℝ, IsGoodScale x ε := fun hx ↦ by
    obtain ⟨ε, hε_mem, htop, hbot⟩ :=
      exists_good_contraction hX hPre hInd hClosed hx_pos hx_neg hx hstrict
    exact ⟨ε, hε_mem, primalMixture_mem_of_convex hX ⟨hε_mem.1.le, hε_mem.2.le⟩ hx hx₀, htop, hbot⟩
  have hGood_mono : ∀ {x : C(unitInterval, ℝ)} {ε₁ ε₂ : ℝ},
      IsGoodScale x ε₂ → ε₁ ∈ Set.Ioo (0 : ℝ) 1 → ε₁ ≤ ε₂ → IsGoodScale x ε₁ := by
    intro x ε₁ ε₂ h₂ h₁_mem hle
    have hc_mem : ε₁ / ε₂ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h₁_mem.1.le h₂.1.1.le, (div_le_one h₂.1.1).mpr hle⟩
    have heq : primalMixture ε₁ x x₀ = primalMixture (ε₁ / ε₂) (primalMixture ε₂ x x₀) x₀ := by
      rw [primalMixture_primalMixture_left, div_mul_cancel₀ ε₁ h₂.1.1.ne']
    exact ⟨h₁_mem, heq ▸ hI₀_convex hc_mem h₂.2 hx₀_I₀⟩
  have hGood_common : ∀ {x₁ x₂ : C(unitInterval, ℝ)}, x₁ ∈ X → x₂ ∈ X →
      ∃ ε : ℝ, IsGoodScale x₁ ε ∧ IsGoodScale x₂ ε := by
    intro x₁ x₂ hx₁ hx₂
    obtain ⟨ε₁, hε₁⟩ := hGood_exists hx₁; obtain ⟨ε₂, hε₂⟩ := hGood_exists hx₂
    have hε : min ε₁ ε₂ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min hε₁.1.1 hε₂.1.1, lt_of_le_of_lt (min_le_left _ _) hε₁.1.2⟩
    exact ⟨min ε₁ ε₂, hGood_mono hε₁ hε (min_le_left _ _), hGood_mono hε₂ hε (min_le_right _ _)⟩
  have hGood_scale_indep : ∀ {x : C(unitInterval, ℝ)} {ε₁ ε₂ : ℝ},
      IsGoodScale x ε₁ → IsGoodScale x ε₂ →
        (u₀ (primalMixture ε₁ x x₀) - 1 / 2) / ε₁ =
          (u₀ (primalMixture ε₂ x x₀) - 1 / 2) / ε₂ := by
    have h_le : ∀ {x : C(unitInterval, ℝ)} {a b : ℝ},
        IsGoodScale x a → IsGoodScale x b → a ≤ b →
          (u₀ (primalMixture a x x₀) - 1 / 2) / a =
            (u₀ (primalMixture b x x₀) - 1 / 2) / b := by
      intro x a b ha hb hab
      have hc_mem : a / b ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ha.1.1.le hb.1.1.le, (div_le_one hb.1.1).mpr hab⟩
      have heq : primalMixture a x x₀ = primalMixture (a / b) (primalMixture b x x₀) x₀ := by
        rw [primalMixture_primalMixture_left, div_mul_cancel₀ a hb.1.1.ne']
      rw [heq, hu₀_affine hb.2 hx₀_I₀ hc_mem, hu₀_x₀]
      field_simp [ha.1.1.ne', hb.1.1.ne']; ring
    intro x ε₁ ε₂ h₁ h₂
    exact (le_total ε₁ ε₂).elim (h_le h₁ h₂) fun hle ↦ (h_le h₂ h₁ hle).symm
  let V : C(unitInterval, ℝ) → ℝ := fun x ↦
    if hx : x ∈ X then
      let ε := (hGood_exists hx).choose
      (u₀ (primalMixture ε x x₀) - 1 / 2) / ε + 1 / 2
    else 0
  have hV_eq : ∀ {x : C(unitInterval, ℝ)} (hx : x ∈ X) {ε : ℝ} (hε : IsGoodScale x ε),
      V x = (u₀ (primalMixture ε x x₀) - 1 / 2) / ε + 1 / 2 := fun hx _ hε ↦ by
    have hdef : V _ = (u₀ (primalMixture (hGood_exists hx).choose _ x₀) - 1 / 2) /
        (hGood_exists hx).choose + 1 / 2 := dite_eq_left hx
    rw [hdef, hGood_scale_indep (hGood_exists hx).choose_spec hε]
  have hV_on_I₀ : ∀ {y : C(unitInterval, ℝ)} (hy : y ∈ I₀), V y = u₀ y := fun hy ↦ by
    have hhalf_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hGood_half : IsGoodScale _ (1 / 2) :=
      ⟨⟨by norm_num, by norm_num⟩, hI₀_convex hhalf_Icc hy hx₀_I₀⟩
    rw [hV_eq hy.1 hGood_half, hu₀_affine hy hx₀_I₀ hhalf_Icc, hu₀_x₀]; ring
  have hV_affine : IsAffineOn X V := by
    intro x₁ x₂ hx₁ hx₂ l hl
    obtain ⟨ε, h₁, h₂⟩ := hGood_common hx₁ hx₂
    have h_mix_eq := primalMixture_distrib_right ε l x₁ x₂ x₀
    have h_mix_good : IsGoodScale (primalMixture l x₁ x₂) ε :=
      ⟨h₁.1, h_mix_eq ▸ hI₀_convex hl h₁.2 h₂.2⟩
    rw [hV_eq (primalMixture_mem_of_convex hX hl hx₁ hx₂) h_mix_good,
      hV_eq hx₁ h₁, hV_eq hx₂ h₂, h_mix_eq, hu₀_affine h₁.2 h₂.2 hl]
    field_simp [h₁.1.1.ne']; ring
  have hV_rep : RepresentsOn X r V := by
    intro x₁ x₂ hx₁ hx₂
    obtain ⟨ε, h₁, h₂⟩ := hGood_common hx₁ hx₂
    rw [hInd hx₁ hx₂ hx₀ h₁.1, hu₀_rep h₁.2 h₂.2, hV_eq hx₁ h₁, hV_eq hx₂ h₂]
    refine ⟨fun h ↦ add_le_add_left
      (div_le_div_of_nonneg_right (sub_le_sub_right h _) h₁.1.1.le) _, fun h ↦ ?_⟩
    have hdiv : (u₀ (primalMixture ε x₂ x₀) - 1 / 2) / ε ≤
        (u₀ (primalMixture ε x₁ x₀) - 1 / 2) / ε := by linarith
    linarith [(div_le_div_iff_of_pos_right h₁.1.1).mp hdiv]
  have hV_cont : ContinuousOn V X :=
    continuousOn_of_representsOn_isAffineOn hX hClosed hV_rep hV_affine
  refine ⟨V, hV_rep, hV_affine, hV_cont, x_pos, x_neg, hx_pos, hx_neg, ?_⟩
  have h1 : V x_pos = 1 := by
    have h := hV_on_I₀ (hseg_mem_I₀ ⟨zero_le_one, le_rfl⟩)
    rw [hu₀_seg ⟨zero_le_one, le_rfl⟩] at h; simpa [seg] using h
  have h0 : V x_neg = 0 := by
    have h := hV_on_I₀ (hseg_mem_I₀ ⟨le_rfl, zero_le_one⟩)
    rw [hu₀_seg ⟨le_rfl, zero_le_one⟩] at h; simpa [seg] using h
  rw [h1, h0]; exact one_ne_zero

/-- Uniform-norm $\varepsilon$-$\delta$ form of relative uniform continuity on a domain
$X \subset C([0, 1])$. -/
theorem exists_delta_of_continuousOn {X : Set C(unitInterval, ℝ)} {V : C(unitInterval, ℝ) → ℝ}
    (hV : ContinuousOn V X) {x : C(unitInterval, ℝ)} (hx : x ∈ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃y : C(unitInterval, ℝ)⦄, y ∈ X → ‖y - x‖ < δ → |V y - V x| < ε := by
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hV x hx ε hε
  exact ⟨δ, hδ_pos, fun y hy hnorm ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using hδ y hy (by simpa [dist_eq_norm] using hnorm)⟩

/-! ### 4. Transport to the Inverse Chart $Y$ and Dual Mixture-Space Axioms -/

/-- The transported preference relation $\succsim_Y$ on $C([0, 1])$ induced by curve inversion:
$F \succsim_Y G \iff F^{-1} \succsim G^{-1}$. -/
def dualTransportRel (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (F G : C(unitInterval, ℝ)) : Prop := r (curveInv F) (curveInv G)

theorem dualTransportRel_def (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (F G : C(unitInterval, ℝ)) : dualTransportRel r F G = r (curveInv F) (curveInv G) := rfl

@[simp, grind =]
theorem dualTransportRel_iff (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    (F G : C(unitInterval, ℝ)) : dualTransportRel r F G ↔ r (curveInv F) (curveInv G) := Iff.rfl

theorem dualTransportRel_curveInv_iff (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    dualTransportRel r (curveInv L) (curveInv M) ↔ r L M := by
  rw [dualTransportRel_iff, curveInv_curveInv_of_mem_strictLorenzDomain hL,
    curveInv_curveInv_of_mem_strictLorenzDomain hM]

/-- Completeness and transitivity pass from a Lorenz preference relation $r$ to `dualTransportRel r`
on `InverseLorenzDomain`. -/
theorem isCompletePreorderOn_dualTransportRel
    {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop} (hr : IsLorenzPreferenceRel r) :
    IsCompletePreorderOn InverseLorenzDomain (dualTransportRel r) :=
  ⟨fun _ _ hF hG ↦ hr.completePreorder.1
      (curveInv_mem_strictLorenzDomain hF).1 (curveInv_mem_strictLorenzDomain hG).1,
   fun _ _ _ hF hG hH hFG hGH ↦ hr.completePreorder.2
      (curveInv_mem_strictLorenzDomain hF).1 (curveInv_mem_strictLorenzDomain hG).1
      (curveInv_mem_strictLorenzDomain hH).1 hFG hGH⟩

/-- Dual mixture independence on $\mathcal{L}^\uparrow$ becomes ordinary mixture independence of
`dualTransportRel r` on `InverseLorenzDomain`. -/
theorem satisfiesMixtureIndependenceOn_dualTransportRel
    {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop} (hr : IsLorenzPreferenceRel r) :
    SatisfiesMixtureIndependenceOn InverseLorenzDomain (dualTransportRel r) := by
  intro F G H hF hG hH l hl
  rw [dualTransportRel_iff, dualTransportRel_iff,
    curveInv_primalMixture l hF hH, curveInv_primalMixture l hG hH]
  exact hr.dualIndependence (curveInv_mem_strictLorenzDomain hF)
    (curveInv_mem_strictLorenzDomain hG) (curveInv_mem_strictLorenzDomain hH) hl

/-- Closed-graph continuity passes to `dualTransportRel r` on `InverseLorenzDomain` via
`inversionHomeomorph`. -/
theorem satisfiesClosedGraphOn_dualTransportRel
    {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop} (hr : IsLorenzPreferenceRel r) :
    SatisfiesClosedGraphOn InverseLorenzDomain (dualTransportRel r) := by
  let ψ : InverseLorenzDomain → LorenzDomain := fun F ↦
    ⟨(inversionHomeomorph.symm F).1,
      strictLorenzDomain_subset_lorenzDomain (inversionHomeomorph.symm F).2⟩
  have hψ_cont : Continuous ψ :=
    (continuous_subtype_val.comp inversionHomeomorph.symm.continuous).subtype_mk _
  exact hr.uniformContinuity.preimage
    ((hψ_cont.comp continuous_fst).prodMk (hψ_cont.comp continuous_snd))

/-- Nontriviality on `InverseLorenzDomain` for `dualTransportRel r` follows from nontriviality on
`LorenzDomain` via `nontrivial_on_strictLorenzDomain_of_lorenzDomain`. -/
theorem satisfiesNontrivialityOn_dualTransportRel
    {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop} (hr : IsLorenzPreferenceRel r) :
    SatisfiesNontrivialityOn InverseLorenzDomain (dualTransportRel r) := by
  obtain ⟨L, hL, M, hM, hLM⟩ := nontrivial_on_strictLorenzDomain_of_lorenzDomain
    hr.completePreorder hr.uniformContinuity hr.nontriviality.1
  refine ⟨curveInv L, curveInv_mem_inverseLorenzDomain hL,
    curveInv M, curveInv_mem_inverseLorenzDomain hM, ?_⟩
  rwa [strictRel_iff, dualTransportRel_curveInv_iff r hL hM, dualTransportRel_curveInv_iff r hM hL]

/-! ### 5. Paired Continuous Affine Representatives and Common-Domain Deficiencies -/

/-- A pair of continuous nonconstant affine representatives $(U, W_Y)$ for a Lorenz preference
relation $r$ on $\mathcal{L}$ and its inverse transport `dualTransportRel r` on $Y$. -/
structure AffineReps (r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop) where
  /-- Primal affine representative $U : C([0, 1]) \to \mathbb{R}$ on $\mathcal{L}$. -/
  U : C(unitInterval, ℝ) → ℝ
  /-- Inverse-chart affine representative $W_Y : C([0, 1]) \to \mathbb{R}$ on $Y$. -/
  W_Y : C(unitInterval, ℝ) → ℝ
  /-- Order representation of $r$ by $U$ on `LorenzDomain`. -/
  represents_U : RepresentsOn LorenzDomain r U
  /-- Mixture affinity of $U$ on `LorenzDomain`. -/
  affine_U : IsAffineOn LorenzDomain U
  /-- Uniform-norm continuity of $U$ on `LorenzDomain`. -/
  continuousOn_U : ContinuousOn U LorenzDomain
  /-- Nonconstancy of $U$ on `LorenzDomain`. -/
  nonconst_U : ∃ x y, x ∈ LorenzDomain ∧ y ∈ LorenzDomain ∧ U x ≠ U y
  /-- Order representation of `dualTransportRel r` by $W_Y$ on `InverseLorenzDomain`. -/
  represents_W_Y : RepresentsOn InverseLorenzDomain (dualTransportRel r) W_Y
  /-- Mixture affinity of $W_Y$ on `InverseLorenzDomain`. -/
  affine_W_Y : IsAffineOn InverseLorenzDomain W_Y
  /-- Uniform-norm continuity of $W_Y$ on `InverseLorenzDomain`. -/
  continuousOn_W_Y : ContinuousOn W_Y InverseLorenzDomain
  /-- Nonconstancy of $W_Y$ on `InverseLorenzDomain`. -/
  nonconst_W_Y : ∃ F G, F ∈ InverseLorenzDomain ∧ G ∈ InverseLorenzDomain ∧ W_Y F ≠ W_Y G

/-- Existence of paired continuous nonconstant affine representatives $(U, W_Y)$ for any relation
satisfying `IsLorenzPreferenceRel`. -/
theorem nonempty_affineReps {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}
    (hr : IsLorenzPreferenceRel r) : Nonempty (AffineReps r) := by
  obtain ⟨U, hU_rep, hU_aff, hU_cont, hU_nc⟩ :=
    exists_continuous_affine_rep_on_convex convex_lorenzDomain
      hr.completePreorder hr.primalIndependence hr.uniformContinuity hr.nontriviality.1
  obtain ⟨W_Y, hW_rep, hW_aff, hW_cont, hW_nc⟩ :=
    exists_continuous_affine_rep_on_convex convex_inverseLorenzDomain
      (isCompletePreorderOn_dualTransportRel hr)
      (satisfiesMixtureIndependenceOn_dualTransportRel hr)
      (satisfiesClosedGraphOn_dualTransportRel hr) (satisfiesNontrivialityOn_dualTransportRel hr)
  exact ⟨⟨U, W_Y, hU_rep, hU_aff, hU_cont, hU_nc, hW_rep, hW_aff, hW_cont, hW_nc⟩⟩

variable {r : C(unitInterval, ℝ) → C(unitInterval, ℝ) → Prop}

/-- The dual representative $W(L) := W_Y(L^{-1})$ pulled back to the primal curve space. -/
noncomputable def primalDualRep (reps : AffineReps r) (L : C(unitInterval, ℝ)) : ℝ :=
  reps.W_Y (curveInv L)

theorem primalDualRep_def (reps : AffineReps r) (L : C(unitInterval, ℝ)) :
    primalDualRep reps L = reps.W_Y (curveInv L) := rfl

@[simp]
theorem primalDualRep_equalityCurve (reps : AffineReps r) :
    primalDualRep reps equalityCurve = reps.W_Y equalityCurve := by
  rw [primalDualRep_def, curveInv_equalityCurve]

/-- The primal deficiency functional $D_U(L) := U(E) - U(L)$. -/
def primalDeficiency (reps : AffineReps r) (L : C(unitInterval, ℝ)) : ℝ :=
  reps.U equalityCurve - reps.U L

theorem primalDeficiency_def (reps : AffineReps r) (L : C(unitInterval, ℝ)) :
    primalDeficiency reps L = reps.U equalityCurve - reps.U L := rfl

@[simp]
theorem primalDeficiency_equalityCurve (reps : AffineReps r) :
    primalDeficiency reps equalityCurve = 0 := sub_self _

/-- The dual deficiency functional $D_W(L) := W(E) - W(L)$. -/
noncomputable def dualDeficiency (reps : AffineReps r) (L : C(unitInterval, ℝ)) : ℝ :=
  primalDualRep reps equalityCurve - primalDualRep reps L

theorem dualDeficiency_def (reps : AffineReps r) (L : C(unitInterval, ℝ)) :
    dualDeficiency reps L = primalDualRep reps equalityCurve - primalDualRep reps L := rfl

@[simp]
theorem dualDeficiency_equalityCurve (reps : AffineReps r) :
    dualDeficiency reps equalityCurve = 0 := sub_self _

theorem dualDeficiency_eq_W_Y_sub (reps : AffineReps r) (L : C(unitInterval, ℝ)) :
    dualDeficiency reps L = reps.W_Y equalityCurve - reps.W_Y (curveInv L) := by
  rw [dualDeficiency_def, primalDualRep_equalityCurve, primalDualRep_def]

/-- `primalDualRep` represents $r$ on `StrictLorenzDomain`. -/
theorem representsOn_primalDualRep_strictLorenzDomain (reps : AffineReps r) :
    RepresentsOn StrictLorenzDomain r (primalDualRep reps) := fun _ _ hL hM ↦ by
  have h := reps.represents_W_Y
    (curveInv_mem_inverseLorenzDomain hL) (curveInv_mem_inverseLorenzDomain hM)
  rwa [dualTransportRel_curveInv_iff r hL hM] at h

/-- Continuity of $W(L) = W_Y(L^{-1})$ on `StrictLorenzDomain` in the relative uniform topology. -/
theorem continuousOn_primalDualRep_strictLorenzDomain (reps : AffineReps r) :
    ContinuousOn (primalDualRep reps) StrictLorenzDomain :=
  reps.continuousOn_W_Y.comp continuousOn_curveInv_strictLorenzDomain
    fun _ hL ↦ curveInv_mem_inverseLorenzDomain hL

/-- Dual-mixture affinity of $W$:
$W(L \oplus_\lambda M) = \lambda W(L) + (1 - \lambda)W(M)$ on `StrictLorenzDomain`. -/
theorem primalDualRep_dualMixture (reps : AffineReps r) {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    primalDualRep reps (dualMixture l L M) =
      l * primalDualRep reps L + (1 - l) * primalDualRep reps M := by
  rw [primalDualRep_def, curveInv_dualMixture hl hL hM]
  exact reps.affine_W_Y
    (curveInv_mem_inverseLorenzDomain hL) (curveInv_mem_inverseLorenzDomain hM) hl

theorem primalDeficiency_primalMixture (reps : AffineReps r) {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hM : M ∈ LorenzDomain) :
    primalDeficiency reps (primalMixture l L M) =
      l * primalDeficiency reps L + (1 - l) * primalDeficiency reps M := by
  rw [primalDeficiency_def, primalDeficiency_def, primalDeficiency_def, reps.affine_U hL hM hl]
  ring

theorem dualDeficiency_dualMixture (reps : AffineReps r) {l : ℝ} (hl : l ∈ Set.Icc (0 : ℝ) 1)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    dualDeficiency reps (dualMixture l L M) =
      l * dualDeficiency reps L + (1 - l) * dualDeficiency reps M := by
  rw [dualDeficiency_def, dualDeficiency_def, dualDeficiency_def,
    primalDualRep_dualMixture reps hl hL hM]; ring

/-- Pointwise monotonicity of $U$ on `LorenzDomain` under weak Lorenz dominance. -/
theorem U_mono_of_pointwise (reps : AffineReps r) (hDom : SatisfiesWeakLorenzDominance r)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hM : M ∈ LorenzDomain)
    (hLM : ∀ x : unitInterval, M x ≤ L x) : reps.U M ≤ reps.U L :=
  (reps.represents_U hL hM).mp (hDom hL hM hLM)

/-- Pointwise order reversal under curve inversion on `InverseLorenzDomain`. -/
theorem curveInv_anti_of_pointwise {F G : C(unitInterval, ℝ)}
    (hF : F ∈ InverseLorenzDomain) (hG : G ∈ InverseLorenzDomain)
    (hFG : ∀ x : unitInterval, G x ≤ F x) (y : unitInterval) :
    curveInv F y ≤ curveInv G y := by
  have hinvF := invertible_of_mem_inverseLorenzDomain hF
  have hinvG := invertible_of_mem_inverseLorenzDomain hG
  let x : unitInterval := ⟨curveInv F y, curveInv_mem_unitInterval hinvF y⟩
  have hGx_le : G x ≤ (y : ℝ) := apply_curveInv hinvF y ▸ hFG x
  have hstep : curveInv G ⟨G x, mem_unitInterval_of_invertible hinvG x⟩ ≤ curveInv G y :=
    (strictMono_curveInv hinvG).monotone (Subtype.coe_le_coe.mp hGx_le)
  rwa [curveInv_apply_comp hinvG x] at hstep

/-- Pointwise anti-monotonicity of $W_Y$ on `InverseLorenzDomain` under weak Lorenz dominance:
$F \ge G \implies W_Y(G) \ge W_Y(F)$. -/
theorem W_Y_anti_of_pointwise (reps : AffineReps r) (hDom : SatisfiesWeakLorenzDominance r)
    {F G : C(unitInterval, ℝ)} (hF : F ∈ InverseLorenzDomain) (hG : G ∈ InverseLorenzDomain)
    (hFG : ∀ x : unitInterval, G x ≤ F x) : reps.W_Y F ≤ reps.W_Y G :=
  (reps.represents_W_Y hG hF).mp <|
    hDom (curveInv_mem_strictLorenzDomain hG).1 (curveInv_mem_strictLorenzDomain hF).1
      (curveInv_anti_of_pointwise hF hG hFG)

/-- Nonnegativity of $D_U(L) = U(E) - U(L)$ on `LorenzDomain` under weak Lorenz dominance. -/
theorem primalDeficiency_nonneg (reps : AffineReps r) (hDom : SatisfiesWeakLorenzDominance r)
    {L : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) : 0 ≤ primalDeficiency reps L :=
  sub_nonneg.mpr <| U_mono_of_pointwise reps hDom equalityCurve_mem_lorenzDomain hL fun x ↦
    (nonneg_and_le_of_mem_lorenzDomain hL x).2

/-- Nonnegativity of $D_W(L) = W(E) - W(L)$ on `StrictLorenzDomain` under weak Lorenz dominance. -/
theorem dualDeficiency_nonneg (reps : AffineReps r) (hDom : SatisfiesWeakLorenzDominance r)
    {L : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) : 0 ≤ dualDeficiency reps L :=
  sub_nonneg.mpr <| (representsOn_primalDualRep_strictLorenzDomain reps
    equalityCurve_mem_strictLorenzDomain hL).mp <|
      hDom equalityCurve_mem_lorenzDomain hL.1 fun x ↦ (nonneg_and_le_of_mem_lorenzDomain hL.1 x).2

/-- Characterization of indifference $L \sim M$ on `LorenzDomain` via equality of primal
deficiencies $D_U(L) = D_U(M)$. -/
theorem primalDeficiency_eq_iff_indiffRel (reps : AffineReps r)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hM : M ∈ LorenzDomain) :
    primalDeficiency reps L = primalDeficiency reps M ↔ IndiffRel r L M := by
  rw [primalDeficiency_def, primalDeficiency_def, indiffRel_iff,
    reps.represents_U hL hM, reps.represents_U hM hL]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith⟩

/-- Characterization of indifference $L \sim M$ on `StrictLorenzDomain` via equality of dual
deficiencies $D_W(L) = D_W(M)$. -/
theorem dualDeficiency_eq_iff_indiffRel (reps : AffineReps r)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    dualDeficiency reps L = dualDeficiency reps M ↔ IndiffRel r L M := by
  rw [dualDeficiency_def, dualDeficiency_def, indiffRel_iff,
    representsOn_primalDualRep_strictLorenzDomain reps hL hM,
    representsOn_primalDualRep_strictLorenzDomain reps hM hL]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun h ↦ by linarith⟩

/-- Equivalence of primal and dual deficiency equality on `StrictLorenzDomain`:
$D_U(L) = D_U(M) \iff D_W(L) = D_W(M)$. -/
theorem primalDeficiency_eq_iff_dualDeficiency_eq (reps : AffineReps r)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    primalDeficiency reps L = primalDeficiency reps M ↔
      dualDeficiency reps L = dualDeficiency reps M :=
  (primalDeficiency_eq_iff_indiffRel reps hL.1 hM.1).trans
    (dualDeficiency_eq_iff_indiffRel reps hL hM).symm

/-- Characterization of strict preference $L \succ M$ on `LorenzDomain` via strict primal
deficiency inequality $D_U(L) < D_U(M)$. -/
theorem primalDeficiency_lt_iff_strictRel (reps : AffineReps r)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ LorenzDomain) (hM : M ∈ LorenzDomain) :
    primalDeficiency reps L < primalDeficiency reps M ↔ StrictRel r L M := by
  rw [primalDeficiency_def, primalDeficiency_def, strictRel_iff,
    reps.represents_U hL hM, reps.represents_U hM hL]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ by linarith [lt_of_not_ge h₂]⟩

/-- Characterization of strict preference $L \succ M$ on `StrictLorenzDomain` via strict dual
deficiency inequality $D_W(L) < D_W(M)$. -/
theorem dualDeficiency_lt_iff_strictRel (reps : AffineReps r)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    dualDeficiency reps L < dualDeficiency reps M ↔ StrictRel r L M := by
  rw [dualDeficiency_def, dualDeficiency_def, strictRel_iff,
    representsOn_primalDualRep_strictLorenzDomain reps hL hM,
    representsOn_primalDualRep_strictLorenzDomain reps hM hL]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ by linarith [lt_of_not_ge h₂]⟩

/-- Equivalence of strict primal and dual deficiency inequalities on `StrictLorenzDomain`:
$D_U(L) < D_U(M) \iff D_W(L) < D_W(M)$. -/
theorem primalDeficiency_lt_iff_dualDeficiency_lt (reps : AffineReps r)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    primalDeficiency reps L < primalDeficiency reps M ↔
      dualDeficiency reps L < dualDeficiency reps M :=
  (primalDeficiency_lt_iff_strictRel reps hL.1 hM.1).trans
    (dualDeficiency_lt_iff_strictRel reps hL hM).symm

/-- Equivalence of weak primal and dual deficiency inequalities on `StrictLorenzDomain`:
$D_U(L) \le D_U(M) \iff D_W(L) \le D_W(M)$. -/
theorem primalDeficiency_le_iff_dualDeficiency_le (reps : AffineReps r)
    {L M : C(unitInterval, ℝ)} (hL : L ∈ StrictLorenzDomain) (hM : M ∈ StrictLorenzDomain) :
    primalDeficiency reps L ≤ primalDeficiency reps M ↔
      dualDeficiency reps L ≤ dualDeficiency reps M := by
  have hU : primalDeficiency reps L ≤ primalDeficiency reps M ↔ r L M := by
    rw [primalDeficiency_def, primalDeficiency_def, reps.represents_U hL.1 hM.1]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hW : dualDeficiency reps L ≤ dualDeficiency reps M ↔ r L M := by
    rw [dualDeficiency_def, dualDeficiency_def,
      representsOn_primalDualRep_strictLorenzDomain reps hL hM]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact hU.trans hW.symm

end Papers.arxiv_2610_40312
