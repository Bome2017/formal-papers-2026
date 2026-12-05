module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Rayna Andreeva, Vladimir A.
   Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie, "Neural collapse in the
   orthoplex regime", arXiv:2603.20587 (v1), https://arxiv.org/abs/2603.20587. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_20587.Defs
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Orthoplex Structure Theorem and Absence of Tammes Rattlers

This module formalizes the structural classification of spherical configurations achieving equality
in Rankin's orthoplex bound (`sphericalMaxInner X = 0` for $d + 2 \le n \le 2d$), the resulting
absence of Tammes rattlers, and the existence of origin-centered regular simplices in subspaces
of sufficient dimension (`arXiv:2603.20587v1`, Sections 3–4).

## Main declarations

- `orthoplex_structure_theorem`: decomposition of a spherical configuration with $\alpha(X) = 0$
  and $d + 2 \le n \le 2d$ into mutually orthogonal spans of an independent block $S_0$ and
  $l \ge n - d$ minimal dependent blocks $S_1, \dots, S_l$.
- `no_tammes_rattlers` and `isSphericalCodeMin_no_tammes_rattlers`: every spherical configuration
  with $\alpha(X) = 0$ and every spherical code (`IsSphericalCodeMin`) in the orthoplex regime has
  no Tammes rattler.
- `exists_orthoplexStructure_witness`: non-vacuity witness on `crossPolytopeCode 2` for
  $(d, n) = (2, 4)$.
- `exists_originRegularSimplex_in_subspace`: existence of a $k$-point origin-centered regular
  simplex on the unit sphere inside any subspace $U \subseteq \mathbb{R}^d$ with
  $k \le \dim U + 1$.

## Source correspondence

- `nc_submitted_version.tex`, Section 3 (`lem.no Tammes rattlers`,
  `prop.orthoplex structure theorem`), and Section 4 (subspace regular simplex construction).
-/

namespace Papers.arxiv_2603_20587

open scoped InnerProductSpace
open Finset Set

public section

/-! ### Obtuse-Angle Graph and Connected-Component Sign-Definiteness -/

/-- The obtuse-angle graph on `Fin n` joining distinct indices `i ≠ j` with `⟪X i, X j⟫_ℝ < 0`. -/
private def obtuseGraph {d n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ⟪X i, X j⟫_ℝ < 0
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [real_inner_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma sphericalMaxInner_le_iff_of_cfg {d n : ℕ} (hn : 2 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) (r : ℝ) :
    sphericalMaxInner X ≤ r ↔ ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ ≤ r := by
  rw [sphericalMaxInner_def]
  refine ⟨fun h i j hij ↦ ?_, fun h ↦ ?_⟩
  · have hbdd : BddAbove {s : ℝ | ∃ (a b : Fin n), a ≠ b ∧ s = ⟪X a, X b⟫_ℝ} :=
      ⟨1, by rintro _ ⟨a, b, _, rfl⟩; exact hX.inner_le_one a b⟩
    exact (le_csSup hbdd ⟨i, j, hij, rfl⟩).trans h
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [i0, i1] at hv
      omega
    refine csSup_le ⟨⟪X i0, X i1⟫_ℝ, i0, i1, h01, rfl⟩ ?_
    rintro _ ⟨i, j, hij, rfl⟩
    exact h i j hij

private lemma inner_eq_zero_of_not_adj {d n : ℕ} {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (h_nonpos : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ ≤ 0)
    {i j : Fin n} (hne : i ≠ j) (hnadj : ¬ (obtuseGraph X).Adj i j) :
    ⟪X i, X j⟫_ℝ = 0 := by
  have hnotlt : ¬ ⟪X i, X j⟫_ℝ < 0 := fun hlt ↦ hnadj ⟨hne, hlt⟩
  linarith [h_nonpos i j hne]

private lemma span_image_isOrtho_of_inner_eq_zero {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)} {A B : Finset (Fin n)}
    (h : ∀ i ∈ A, ∀ j ∈ B, ⟪X i, X j⟫_ℝ = 0) :
    Submodule.span ℝ (X '' (A : Set (Fin n))) ⟂
      Submodule.span ℝ (X '' (B : Set (Fin n))) := by
  intro u hu v hv
  induction hu using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, hi, rfl⟩
    induction hv using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨j, hj, rfl⟩
      rw [real_inner_comm]
      exact h i hi j hj
    | zero => exact inner_zero_left _
    | add y₁ y₂ _ _ ih₁ ih₂ => rw [inner_add_left, ih₁, ih₂, add_zero]
    | smul r y _ ih => rw [inner_smul_left, ih, mul_zero]
  | zero => exact inner_zero_right _
  | add u₁ u₂ _ _ ih₁ ih₂ => rw [inner_add_right, ih₁, ih₂, add_zero]
  | smul r u _ ih => rw [inner_smul_right, ih, mul_zero]

private lemma pos_nonpos_not_adj_of_sum_eq_zero {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (h_nonpos : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ ≤ 0)
    {S : Finset (Fin n)} {c : Fin n → ℝ} (hc : ∑ i ∈ S, c i • X i = 0) :
    (∀ i ∈ S, 0 < c i → ∀ j ∈ S, c j ≤ 0 → ¬ (obtuseGraph X).Adj i j) ∧
      (∀ i ∈ S, c i < 0 → ∀ j ∈ S, 0 ≤ c j → ¬ (obtuseGraph X).Adj i j) := by
  classical
  let P := S.filter fun i ↦ 0 < c i
  let N := S.filter fun i ↦ c i < 0
  let Z := S.filter fun i ↦ c i = 0
  have hS_split : ∑ i ∈ S, c i • X i =
      (∑ i ∈ P, c i • X i) + (∑ i ∈ N, c i • X i) + (∑ i ∈ Z, c i • X i) := by
    have hPN : Disjoint P N := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hPZ : Disjoint P Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne' h2
    have hNZ : Disjoint N Z := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.ne h2
    have hunion : P ∪ N ∪ Z = S := by
      ext i
      simp only [P, N, Z, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
      · intro hi
        rcases lt_trichotomy (c i) 0 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨hi, hlt⟩)
        · exact Or.inr ⟨hi, heq⟩
        · exact Or.inl (Or.inl ⟨hi, hgt⟩)
    calc ∑ i ∈ S, c i • X i
        = ∑ i ∈ P ∪ N ∪ Z, c i • X i := by rw [hunion]
      _ = ∑ i ∈ P ∪ N, c i • X i + ∑ i ∈ Z, c i • X i :=
          Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hPZ, hNZ⟩)
      _ = (∑ i ∈ P, c i • X i) + (∑ i ∈ N, c i • X i) + (∑ i ∈ Z, c i • X i) := by
          rw [Finset.sum_union hPN]
  have hZ_zero : ∑ i ∈ Z, c i • X i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hci : c i = 0 := (Finset.mem_filter.mp hi).2
    simp [hci]
  have hP_eq : ∑ i ∈ P, c i • X i = -(∑ j ∈ N, c j • X j) := by
    have hsum0 : (∑ i ∈ P, c i • X i) + (∑ i ∈ N, c i • X i) = 0 := by
      rw [hS_split, hZ_zero, add_zero] at hc
      exact hc
    exact eq_neg_of_add_eq_zero_left hsum0
  have hPN_nonpos : ∀ i ∈ P, ∀ j ∈ N, c i * (-c j) * ⟪X i, X j⟫_ℝ ≤ 0 := by
    intro i hi j hj
    have hci : 0 < c i := (Finset.mem_filter.mp hi).2
    have hcj : c j < 0 := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun h ↦ by subst h; linarith
    have hmul : 0 < c i * (-c j) := mul_pos hci (neg_pos.mpr hcj)
    exact mul_nonpos_of_nonneg_of_nonpos hmul.le (h_nonpos i j hij)
  have hnorm_sq : ‖∑ i ∈ P, c i • X i‖ ^ 2 =
      ∑ i ∈ P, ∑ j ∈ N, c i * (-c j) * ⟪X i, X j⟫_ℝ := by
    have hinner_eq : ⟪∑ i ∈ P, c i • X i, ∑ i ∈ P, c i • X i⟫_ℝ =
        ⟪∑ i ∈ P, c i • X i, -(∑ j ∈ N, c j • X j)⟫_ℝ := by
      rw [hP_eq]
    rw [← real_inner_self_eq_norm_sq, hinner_eq, inner_neg_right,
      sum_inner, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  have hsum_PN_nonpos : ∑ i ∈ P, ∑ j ∈ N, c i * (-c j) * ⟪X i, X j⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ Finset.sum_nonpos fun j hj ↦ hPN_nonpos i hi j hj
  have hnorm_zero : ‖∑ i ∈ P, c i • X i‖ ^ 2 = 0 := by
    linarith [sq_nonneg ‖∑ i ∈ P, c i • X i‖, hnorm_sq, hsum_PN_nonpos]
  have hP_zero : ∑ i ∈ P, c i • X i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)
  have hN_zero : ∑ j ∈ N, (-c j) • X j = 0 := by
    have : -(∑ j ∈ N, c j • X j) = 0 := by rw [← hP_eq, hP_zero]
    simpa [neg_smul, Finset.sum_neg_distrib] using this
  have hPN_eq_zero : ∀ i ∈ P, ∀ j ∈ N, ⟪X i, X j⟫_ℝ = 0 := by
    have hsum0 : ∑ i ∈ P, ∑ j ∈ N, c i * (-c j) * ⟪X i, X j⟫_ℝ = 0 := by
      linarith [hnorm_sq, hnorm_zero]
    rw [Finset.sum_eq_zero_iff_of_nonpos fun i hi ↦
      Finset.sum_nonpos fun j hj ↦ hPN_nonpos i hi j hj] at hsum0
    intro i hi j hj
    have hrow := (Finset.sum_eq_zero_iff_of_nonpos fun j' hj' ↦ hPN_nonpos i hi j' hj').mp
      (hsum0 i hi) j hj
    have hci : c i ≠ 0 := ((Finset.mem_filter.mp hi).2).ne'
    have hcj : -c j ≠ 0 := (neg_pos.mpr (Finset.mem_filter.mp hj).2).ne'
    rcases mul_eq_zero.mp hrow with hprod | hinner
    · exact absurd hprod (mul_ne_zero hci hcj)
    · exact hinner
  have hPZ_eq_zero : ∀ i ∈ P, ∀ z ∈ Z, ⟪X i, X z⟫_ℝ = 0 := by
    intro i hi z hz
    have hsum0 : ∑ i' ∈ P, c i' * ⟪X i', X z⟫_ℝ = 0 := by
      have : ⟪∑ i' ∈ P, c i' • X i', X z⟫_ℝ = 0 := by rw [hP_zero, inner_zero_left]
      simpa [sum_inner, inner_smul_left] using this
    have hnonpos' : ∀ i' ∈ P, c i' * ⟪X i', X z⟫_ℝ ≤ 0 := by
      intro i' hi'
      have hci' : 0 < c i' := (Finset.mem_filter.mp hi').2
      have hcz : c z = 0 := (Finset.mem_filter.mp hz).2
      have hne' : i' ≠ z := fun h ↦ by subst h; linarith
      exact mul_nonpos_of_nonneg_of_nonpos hci'.le (h_nonpos i' z hne')
    have hterm := (Finset.sum_eq_zero_iff_of_nonpos hnonpos').mp hsum0 i hi
    have hci : c i ≠ 0 := ((Finset.mem_filter.mp hi).2).ne'
    exact (mul_eq_zero.mp hterm).resolve_left hci
  have hNZ_eq_zero : ∀ j ∈ N, ∀ z ∈ Z, ⟪X j, X z⟫_ℝ = 0 := by
    intro j hj z hz
    have hsum0 : ∑ j' ∈ N, (-c j') * ⟪X j', X z⟫_ℝ = 0 := by
      have : ⟪∑ j' ∈ N, (-c j') • X j', X z⟫_ℝ = 0 := by rw [hN_zero, inner_zero_left]
      simpa [sum_inner, inner_smul_left] using this
    have hnonpos' : ∀ j' ∈ N, (-c j') * ⟪X j', X z⟫_ℝ ≤ 0 := by
      intro j' hj'
      have hcj' : 0 < -c j' := neg_pos.mpr (Finset.mem_filter.mp hj').2
      have hcz : c z = 0 := (Finset.mem_filter.mp hz).2
      have hne' : j' ≠ z := fun h ↦ by subst h; linarith
      exact mul_nonpos_of_nonneg_of_nonpos hcj'.le (h_nonpos j' z hne')
    have hterm := (Finset.sum_eq_zero_iff_of_nonpos hnonpos').mp hsum0 j hj
    have hcj : -c j ≠ 0 := (neg_pos.mpr (Finset.mem_filter.mp hj).2).ne'
    exact (mul_eq_zero.mp hterm).resolve_left hcj
  refine ⟨?_, ?_⟩
  · intro i hi hci j hj hcj hadj
    have hiP : i ∈ P := Finset.mem_filter.mpr ⟨hi, hci⟩
    rcases lt_or_eq_of_le hcj with hneg | hzero
    · exact absurd (hPN_eq_zero i hiP j (Finset.mem_filter.mpr ⟨hj, hneg⟩)) hadj.2.ne
    · exact absurd (hPZ_eq_zero i hiP j (Finset.mem_filter.mpr ⟨hj, hzero⟩)) hadj.2.ne
  · intro i hi hci j hj hcj hadj
    have hiN : i ∈ N := Finset.mem_filter.mpr ⟨hi, hci⟩
    rcases lt_or_eq_of_le hcj with hpos | hzero
    · have hinner := hPN_eq_zero j (Finset.mem_filter.mpr ⟨hj, hpos⟩) i hiN
      rw [real_inner_comm] at hinner
      exact absurd hinner hadj.2.ne
    · exact absurd (hNZ_eq_zero i hiN j (Finset.mem_filter.mpr ⟨hj, hzero.symm⟩)) hadj.2.ne

private lemma eq_zero_on_component_of_exists_eq_zero {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (h_nonpos : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ ≤ 0)
    (C : (obtuseGraph X).ConnectedComponent)
    {S : Finset (Fin n)} (hS : ∀ i : Fin n, i ∈ S ↔ i ∈ C)
    {c : Fin n → ℝ} (hc : ∑ i ∈ S, c i • X i = 0)
    {i₀ : Fin n} (hi₀ : i₀ ∈ S) (hci₀ : c i₀ = 0) :
    ∀ j ∈ S, c j = 0 := by
  obtain ⟨hpos_neg, hneg_pos⟩ := pos_nonpos_not_adj_of_sum_eq_zero h_nonpos hc
  have hwalk_pos : ∀ {u v : Fin n}, (obtuseGraph X).Walk u v → u ∈ S → 0 < c u → 0 < c v := by
    intro u v p
    induction p with
    | nil => intro _ hu; exact hu
    | @cons u w v hadj p ih =>
      intro hu hcu
      have hw : w ∈ S := (hS w).mpr (C.mem_supp_of_adj_mem_supp ((hS u).mp hu) hadj)
      by_cases hcw : c w ≤ 0
      · exact absurd hadj (hpos_neg u hu hcu w hw hcw)
      · exact ih hw (not_le.mp hcw)
  have hwalk_neg : ∀ {u v : Fin n}, (obtuseGraph X).Walk u v → u ∈ S → c u < 0 → c v < 0 := by
    intro u v p
    induction p with
    | nil => intro _ hu; exact hu
    | @cons u w v hadj p ih =>
      intro hu hcu
      have hw : w ∈ S := (hS w).mpr (C.mem_supp_of_adj_mem_supp ((hS u).mp hu) hadj)
      by_cases hcw : 0 ≤ c w
      · exact absurd hadj (hneg_pos u hu hcu w hw hcw)
      · exact ih hw (not_le.mp hcw)
  intro j hj
  have hreach : (obtuseGraph X).Reachable j i₀ :=
    C.reachable_of_mem_supp ((hS j).mp hj) ((hS i₀).mp hi₀)
  rcases hreach with ⟨p⟩
  rcases lt_trichotomy (c j) 0 with hlt | heq | hgt
  · exact absurd (hwalk_neg p hj hlt) (by linarith)
  · exact heq
  · exact absurd (hwalk_pos p hj hgt) (by linarith)

/-! ### Component Dimension Dichotomy and Orthogonal Direct Sums -/

private lemma card_component_eq_finrank_or_add_one {d n : ℕ}
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (h_nonpos : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ ≤ 0)
    (C : (obtuseGraph X).ConnectedComponent)
    {S : Finset (Fin n)} (hS : ∀ i : Fin n, i ∈ S ↔ i ∈ C) :
    S.card = Module.finrank ℝ (Submodule.span ℝ (X '' (S : Set (Fin n)))) ∨
      S.card = Module.finrank ℝ (Submodule.span ℝ (X '' (S : Set (Fin n)))) + 1 := by
  classical
  let V := Submodule.span ℝ (X '' (S : Set (Fin n)))
  let L : (S → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c ↦
        ⟨∑ i : S, c i • X i.1, Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, i.2, rfl⟩)⟩
      map_add' := fun a b ↦ by
        ext
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a ↦ by
        ext
        simp [mul_smul, Finset.smul_sum] }
  have hrange : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hy' : y ∈ (LinearMap.range L).map V.subtype := by
      refine Submodule.span_le.mpr ?_ hy
      rintro _ ⟨i, hi, rfl⟩
      refine ⟨L (Pi.single ⟨i, hi⟩ 1), ⟨Pi.single ⟨i, hi⟩ 1, rfl⟩, ?_⟩
      simp [L, Pi.single_apply]
    rcases hy' with ⟨z, hz, hzy⟩
    have : z = ⟨y, hy⟩ := Subtype.ext hzy
    rwa [← this]
  obtain ⟨i₀, hi₀C⟩ := C.nonempty_supp
  have hi₀ : i₀ ∈ S := (hS i₀).mpr hi₀C
  let ev : LinearMap.ker L →ₗ[ℝ] ℝ :=
    { toFun := fun c ↦ c.1 ⟨i₀, hi₀⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hev_inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro c hc0
    ext ⟨j, hj⟩
    let cExt : Fin n → ℝ := fun i ↦ if hi : i ∈ S then c.1 ⟨i, hi⟩ else 0
    have hsum_cExt : ∑ i ∈ S, cExt i • X i = 0 := by
      have hLc : (L c.1).1 = 0 := congrArg Subtype.val c.2
      have heq : ∑ i ∈ S, cExt i • X i = ∑ i : S, c.1 i • X i.1 := by
        rw [← Finset.sum_coe_sort S (fun i ↦ cExt i • X i)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [cExt, i.2]
      rw [heq]
      exact hLc
    have hci₀ : cExt i₀ = 0 := by
      have hc0' : c.1 ⟨i₀, hi₀⟩ = 0 := hc0
      simpa [cExt, hi₀] using hc0'
    have hall := eq_zero_on_component_of_exists_eq_zero h_nonpos C hS hsum_cExt hi₀ hci₀ j hj
    simpa [cExt, hj] using hall
  have hker_le : Module.finrank ℝ (LinearMap.ker L) ≤ 1 := by
    calc Module.finrank ℝ (LinearMap.ker L)
        ≤ Module.finrank ℝ ℝ := LinearMap.finrank_le_finrank_of_injective hev_inj
      _ = 1 := Module.finrank_self ℝ
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_coe] at hrk
  dsimp only [V] at hrk
  omega

private lemma finrank_iSup_eq_sum_of_isOrtho {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : Finset ι) (W : ι → Submodule ℝ E)
    (hortho : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → W a ⟂ W b) :
    Module.finrank ℝ ((⨆ (a) (_ : a ∈ T), W a) : Submodule ℝ E) =
      ∑ a ∈ T, Module.finrank ℝ (W a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T' ha ih =>
    let U : Submodule ℝ E := ⨆ (b) (_ : b ∈ T'), W b
    have hsup : ((⨆ (b) (_ : b ∈ insert a T'), W b) : Submodule ℝ E) = W a ⊔ U := by
      simp [U, Finset.mem_insert, iSup_or, iSup_sup_eq]
    have hortho' : W a ⟂ U := by
      rw [Submodule.isOrtho_iSup_right]
      intro b
      rw [Submodule.isOrtho_iSup_right]
      intro hb
      exact hortho a (Finset.mem_insert_self a T') b (Finset.mem_insert_of_mem hb)
        (fun h ↦ ha (h ▸ hb))
    have hinf : W a ⊓ U = ⊥ := hortho'.disjoint.eq_bot
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq (W a) U
    rw [hinf, finrank_bot, add_zero] at hdim
    rw [hsup, hdim, Finset.sum_insert ha,
      ih fun b hb c hc hbc ↦ hortho b (Finset.mem_insert_of_mem hb)
        c (Finset.mem_insert_of_mem hc) hbc]

private lemma span_biUnion_eq_iSup {d n : ℕ} {ι : Type*}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) (T : Finset ι) (F : ι → Finset (Fin n)) :
    Submodule.span ℝ (X '' ((T.biUnion F : Finset (Fin n)) : Set (Fin n))) =
      ⨆ (a) (_ : a ∈ T), Submodule.span ℝ (X '' (F a : Set (Fin n))) := by
  have hcoe : ((T.biUnion F : Finset (Fin n)) : Set (Fin n)) =
      ⋃ a ∈ T, (F a : Set (Fin n)) := by
    ext i
    simp
  rw [hcoe, Set.image_iUnion₂, Submodule.span_iUnion₂]

/-! ### Main Structural Theorems -/

/-- **Proposition 10** (`prop.orthoplex structure theorem` in `nc_submitted_version.tex`,
Theorem 2 in King–Mixon–Parshall–Wells 2026): any spherical configuration $X = \{x_i\}_{i \in [n]}$
in $S^{d-1}$ with $d \ge 2$, $d + 2 \le n \le 2d$, and $\alpha(X) = 0$ decomposes into a possibly
empty linearly independent block $S_0$ and $l \ge n - d$ minimally dependent blocks
$S_1, \dots, S_l$ whose spans are mutually orthogonal. -/
theorem orthoplex_structure_theorem {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : IsSphericalConfig X) (halpha : sphericalMaxInner X = 0) :
    ∃ (l : ℕ) (S0 : Finset (Fin n)) (S : Fin l → Finset (Fin n)),
      n - d ≤ l ∧
      (∀ a : Fin l, Disjoint S0 (S a)) ∧
      (∀ a b : Fin l, a ≠ b → Disjoint (S a) (S b)) ∧
      S0 ∪ Finset.univ.biUnion S = Finset.univ ∧
      S0.card = Module.finrank ℝ (Submodule.span ℝ (X '' (S0 : Set (Fin n)))) ∧
      (∀ a : Fin l,
        (S a).card = Module.finrank ℝ (Submodule.span ℝ (X '' (S a : Set (Fin n)))) + 1) ∧
      (∀ a : Fin l,
        Submodule.span ℝ (X '' (S0 : Set (Fin n))) ⟂
          Submodule.span ℝ (X '' (S a : Set (Fin n)))) ∧
      (∀ a b : Fin l, a ≠ b →
        Submodule.span ℝ (X '' (S a : Set (Fin n))) ⟂
          Submodule.span ℝ (X '' (S b : Set (Fin n)))) := by
  classical
  have hn4 : 4 ≤ n := (Nat.add_le_add_right hd 2).trans hn_lo
  have hn2 : 2 ≤ n := le_trans (by decide) hn4
  have h_nonpos : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ ≤ 0 :=
    (sphericalMaxInner_le_iff_of_cfg hn2 hX 0).mp halpha.le
  let G := obtuseGraph X
  let compFinset : G.ConnectedComponent → Finset (Fin n) :=
    fun C ↦ Finset.univ.filter fun i ↦ i ∈ C
  have hmem_compFinset : ∀ (C : G.ConnectedComponent) (i : Fin n), i ∈ compFinset C ↔ i ∈ C := by
    intro C i
    simp [compFinset]
  have hcomp_disjoint : ∀ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ →
      Disjoint (compFinset C₁) (compFinset C₂) := by
    intro C₁ C₂ hne
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    apply hne
    rw [← (hmem_compFinset C₁ i).mp hi₁, ← (hmem_compFinset C₂ i).mp hi₂]
  have hcomp_ortho : ∀ C₁ C₂ : G.ConnectedComponent, C₁ ≠ C₂ →
      Submodule.span ℝ (X '' (compFinset C₁ : Set (Fin n))) ⟂
        Submodule.span ℝ (X '' (compFinset C₂ : Set (Fin n))) := by
    intro C₁ C₂ hne
    refine span_image_isOrtho_of_inner_eq_zero fun i hi j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp (hcomp_disjoint C₁ C₂ hne) hi (h ▸ hj)
    refine inner_eq_zero_of_not_adj h_nonpos hij fun hadj ↦ hne ?_
    have h1 : G.connectedComponentMk i = C₁ := (hmem_compFinset C₁ i).mp hi
    have h2 : G.connectedComponentMk j = C₂ := (hmem_compFinset C₂ j).mp hj
    rw [← h1, ← h2]
    exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
  let indPred : G.ConnectedComponent → Prop := fun C ↦
    (compFinset C).card =
      Module.finrank ℝ (Submodule.span ℝ (X '' (compFinset C : Set (Fin n))))
  let T0 : Finset G.ConnectedComponent := Finset.univ.filter indPred
  let T1 : Finset G.ConnectedComponent := Finset.univ.filter fun C ↦ ¬ indPred C
  let S0 : Finset (Fin n) := T0.biUnion compFinset
  let l : ℕ := T1.card
  let e : Fin l ≃ T1 := T1.equivFin.symm
  let S : Fin l → Finset (Fin n) := fun a ↦ compFinset (e a).1
  have hS_dep : ∀ a : Fin l,
      (S a).card = Module.finrank ℝ (Submodule.span ℝ (X '' (S a : Set (Fin n)))) + 1 := by
    intro a
    have haT1 : ¬ indPred (e a).1 := (Finset.mem_filter.mp (e a).2).2
    rcases card_component_eq_finrank_or_add_one h_nonpos (e a).1 (hmem_compFinset _) with h0 | h1
    · exact absurd h0 haT1
    · exact h1
  have hS0_disj : ∀ a : Fin l, Disjoint S0 (S a) := by
    intro a
    rw [Finset.disjoint_biUnion_left]
    intro C hC
    refine hcomp_disjoint C (e a).1 fun hEq ↦ ?_
    have h0 : indPred C := (Finset.mem_filter.mp hC).2
    have h1 : ¬ indPred (e a).1 := (Finset.mem_filter.mp (e a).2).2
    exact h1 (hEq ▸ h0)
  have hS_disj : ∀ a b : Fin l, a ≠ b → Disjoint (S a) (S b) := by
    intro a b hab
    refine hcomp_disjoint (e a).1 (e b).1 fun hEq ↦ hab ?_
    exact e.injective (Subtype.ext hEq)
  have hunion : S0 ∪ Finset.univ.biUnion S = Finset.univ := by
    ext i
    simp only [S0, S, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    let C := G.connectedComponentMk i
    by_cases hC : indPred C
    · exact Or.inl ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩,
        (hmem_compFinset C i).mpr rfl⟩
    · refine Or.inr ⟨e.symm ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩⟩, ?_⟩
      have heq : (e (e.symm ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩⟩)).1 = C :=
        congrArg Subtype.val (e.apply_symm_apply _)
      rw [heq]
      exact (hmem_compFinset C i).mpr rfl
  have hS0_dim : S0.card = Module.finrank ℝ (Submodule.span ℝ (X '' (S0 : Set (Fin n)))) := by
    have hcard : S0.card = ∑ C ∈ T0, (compFinset C).card :=
      Finset.card_biUnion fun C₁ _ C₂ _ hne ↦ hcomp_disjoint C₁ C₂ hne
    have hspan : Submodule.span ℝ (X '' (S0 : Set (Fin n))) =
        ⨆ (C) (_ : C ∈ T0), Submodule.span ℝ (X '' (compFinset C : Set (Fin n))) :=
      span_biUnion_eq_iSup X T0 compFinset
    rw [hcard, hspan,
      finrank_iSup_eq_sum_of_isOrtho T0
        (fun C ↦ Submodule.span ℝ (X '' (compFinset C : Set (Fin n))))
        fun C₁ _ C₂ _ hne ↦ hcomp_ortho C₁ C₂ hne]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    exact (Finset.mem_filter.mp hC).2
  have hS0_ortho_S : ∀ a : Fin l,
      Submodule.span ℝ (X '' (S0 : Set (Fin n))) ⟂
        Submodule.span ℝ (X '' (S a : Set (Fin n))) := by
    intro a
    rw [span_biUnion_eq_iSup, Submodule.isOrtho_iSup_left]
    intro C
    rw [Submodule.isOrtho_iSup_left]
    intro hC
    refine hcomp_ortho C (e a).1 fun hEq ↦ ?_
    exact (Finset.mem_filter.mp (e a).2).2 (hEq ▸ (Finset.mem_filter.mp hC).2)
  have hS_ortho_S : ∀ a b : Fin l, a ≠ b →
      Submodule.span ℝ (X '' (S a : Set (Fin n))) ⟂
        Submodule.span ℝ (X '' (S b : Set (Fin n))) := by
    intro a b hab
    exact hcomp_ortho (e a).1 (e b).1 fun hEq ↦ hab (e.injective (Subtype.ext hEq))
  have hl_bound : n - d ≤ l := by
    have hcard_total : n = S0.card + ∑ a : Fin l, (S a).card := by
      have hdisj_all : Disjoint S0 (Finset.univ.biUnion S) := by
        rw [Finset.disjoint_biUnion_right]
        intro a _
        exact hS0_disj a
      have h1 : (S0 ∪ Finset.univ.biUnion S).card = n := by
        rw [hunion, Finset.card_univ, Fintype.card_fin]
      rw [Finset.card_union_of_disjoint hdisj_all,
        Finset.card_biUnion fun a _ b _ hab ↦ hS_disj a b hab] at h1
      exact h1.symm
    let W : Fin l → Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      fun a ↦ Submodule.span ℝ (X '' (S a : Set (Fin n)))
    let U0 : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
      Submodule.span ℝ (X '' (S0 : Set (Fin n)))
    let U1 : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := ⨆ a : Fin l, W a
    have hU0_ortho_U1 : U0 ⟂ U1 := by
      rw [Submodule.isOrtho_iSup_right]
      intro a
      exact hS0_ortho_S a
    have hU1_dim : Module.finrank ℝ U1 = ∑ a : Fin l, Module.finrank ℝ (W a) := by
      have hU1_eq : U1 = ⨆ (a) (_ : a ∈ (Finset.univ : Finset (Fin l))), W a := by
        simp [U1]
      rw [hU1_eq,
        finrank_iSup_eq_sum_of_isOrtho Finset.univ W fun a _ b _ hab ↦ hS_ortho_S a b hab]
    have hsup_dim :
        Module.finrank ℝ ((U0 ⊔ U1 : Submodule ℝ (EuclideanSpace ℝ (Fin d)))) =
          Module.finrank ℝ U0 + Module.finrank ℝ U1 := by
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq U0 U1
      rw [hU0_ortho_U1.disjoint.eq_bot, finrank_bot, add_zero] at hdim
      exact hdim
    have hle_d :
        Module.finrank ℝ ((U0 ⊔ U1 : Submodule ℝ (EuclideanSpace ℝ (Fin d)))) ≤ d := by
      calc Module.finrank ℝ ((U0 ⊔ U1 : Submodule ℝ (EuclideanSpace ℝ (Fin d))))
          ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
        _ = d := finrank_euclideanSpace_fin
    have hsum_S : ∑ a : Fin l, (S a).card = (∑ a : Fin l, Module.finrank ℝ (W a)) + l := by
      simp [W, hS_dep, Finset.sum_add_distrib]
    have hU0_card : S0.card = Module.finrank ℝ U0 := hS0_dim
    by_cases hl_ge : d ≤ l
    · exact (Nat.sub_le_of_le_add (by rw [two_mul] at hn_hi; exact hn_hi)).trans hl_ge
    · omega
  exact ⟨l, S0, S, hl_bound, hS0_disj, hS_disj, hunion, hS0_dim, hS_dep, hS0_ortho_S, hS_ortho_S⟩

/-- **Lemma 9** (`lem.no Tammes rattlers` in `nc_submitted_version.tex`): every spherical
configuration $X = \{x_i\}_{i \in [n]}$ in $S^{d-1}$ with $d \ge 2$, $d + 2 \le n \le 2d$, and
$\alpha(X) = 0$ has no Tammes rattler. -/
theorem no_tammes_rattlers {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : IsSphericalConfig X) (halpha : sphericalMaxInner X = 0) (j : Fin n) :
    ¬ IsTammesRattler X j := by
  rw [isTammesRattler_def, halpha, not_lt]
  obtain ⟨l, S0, S, hl, hS0_disj, hS_disj, hunion, _, hS_dep, hS0_ortho_S, hS_ortho_S⟩ :=
    orthoplex_structure_theorem hd hn_lo hn_hi hX halpha
  have hl2 : 2 ≤ l := by omega
  have hS_nonempty : ∀ a : Fin l, (S a).Nonempty := by
    intro a
    rw [← Finset.card_pos]
    have hcard := hS_dep a
    omega
  have hex_ortho : ∃ i : Fin n, i ≠ j ∧ ⟪X i, X j⟫_ℝ = 0 := by
    have hj_mem : j ∈ S0 ∪ Finset.univ.biUnion S := by
      rw [hunion]
      exact Finset.mem_univ j
    rcases Finset.mem_union.mp hj_mem with hj0 | hjS
    · let a0 : Fin l := ⟨0, by omega⟩
      obtain ⟨i, hi⟩ := hS_nonempty a0
      refine ⟨i, fun hij ↦ Finset.disjoint_left.mp (hS0_disj a0) hj0 (hij ▸ hi), ?_⟩
      rw [real_inner_comm]
      exact (hS0_ortho_S a0).inner_eq
        (Submodule.subset_span ⟨j, hj0, rfl⟩) (Submodule.subset_span ⟨i, hi, rfl⟩)
    · rw [Finset.mem_biUnion] at hjS
      rcases hjS with ⟨a, _, hja⟩
      let b : Fin l := if a.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hba : b ≠ a := by
        intro h
        by_cases ha0 : a.1 = 0
        · simp [b, ha0, Fin.ext_iff] at h
        · simp [b, ha0, Fin.ext_iff] at h
          exact ha0 h.symm
      obtain ⟨i, hi⟩ := hS_nonempty b
      refine ⟨i, fun hij ↦ Finset.disjoint_left.mp (hS_disj b a hba) hi (hij ▸ hja), ?_⟩
      exact (hS_ortho_S b a hba).inner_eq
        (Submodule.subset_span ⟨i, hi, rfl⟩) (Submodule.subset_span ⟨j, hja, rfl⟩)
  obtain ⟨i, hij, hinner⟩ := hex_ortho
  have hbdd : BddAbove {r : ℝ | ∃ i' : Fin n, i' ≠ j ∧ r = ⟪X i', X j⟫_ℝ} := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i', _, rfl⟩
    exact hX.inner_le_one i' j
  rw [← hinner]
  exact le_csSup hbdd ⟨i, hij, rfl⟩

private lemma zero_le_sphericalMaxInner_of_cfg {d n : ℕ} (hd : 2 ≤ d) (hn_lo : d + 2 ≤ n)
    {X : Fin n → EuclideanSpace ℝ (Fin d)} (hX : IsSphericalConfig X) :
    0 ≤ sphericalMaxInner X := by
  have hn4 : 4 ≤ n := (Nat.add_le_add_right hd 2).trans hn_lo
  have hn2 : 2 ≤ n := le_trans (by decide) hn4
  by_contra hlt
  push Not at hlt
  have h_nonpos : ∀ i j : Fin n, i ≠ j → ⟪X i, X j⟫_ℝ ≤ 0 :=
    (sphericalMaxInner_le_iff hn2 X 0).mp hlt.le
  let i₀ : Fin n := ⟨0, by omega⟩
  let C : (obtuseGraph X).ConnectedComponent := (obtuseGraph X).connectedComponentMk i₀
  have hC_univ : ∀ i : Fin n, i ∈ (Finset.univ : Finset (Fin n)) ↔ i ∈ C := by
    intro i
    simp only [Finset.mem_univ, true_iff]
    by_cases hi : i = i₀
    · subst hi
      rfl
    · have hbdd : BddAbove {s : ℝ | ∃ (a b : Fin n), a ≠ b ∧ s = ⟪X a, X b⟫_ℝ} :=
        ⟨1, by rintro _ ⟨a, b, _, rfl⟩; exact hX.inner_le_one a b⟩
      have hle : ⟪X i₀, X i⟫_ℝ ≤ sphericalMaxInner X := by
        rw [sphericalMaxInner_def]
        exact le_csSup hbdd ⟨i₀, i, Ne.symm hi, rfl⟩
      have hadj : (obtuseGraph X).Adj i₀ i := ⟨Ne.symm hi, hle.trans_lt hlt⟩
      exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm
  have hcard := card_component_eq_finrank_or_add_one h_nonpos C hC_univ
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  have hdim_le :
      Module.finrank ℝ
          (Submodule.span ℝ (X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n)))) ≤
        d := by
    calc Module.finrank ℝ
          (Submodule.span ℝ (X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.finrank_le _
      _ = d := finrank_euclideanSpace_fin
  omega

/-- **Lemma 9** (`lem.no Tammes rattlers` in `nc_submitted_version.tex`, spherical-code form):
every spherical code `X` (`IsSphericalCodeMin X`) in $S^{d-1}$ with $d \ge 2$ and
$d + 2 \le n \le 2d$ has no Tammes rattler. -/
theorem isSphericalCodeMin_no_tammes_rattlers {d n : ℕ} (hd : 2 ≤ d)
    (hn_lo : d + 2 ≤ n) (hn_hi : n ≤ 2 * d)
    {X : Fin n → EuclideanSpace ℝ (Fin d)}
    (hX : IsSphericalCodeMin X) :
    ∀ j : Fin n, ¬ IsTammesRattler X j := by
  have hn4 : 4 ≤ n := (Nat.add_le_add_right hd 2).trans hn_lo
  have hn2 : 2 ≤ n := le_trans (by decide) hn4
  let Y₀ : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ InnerProductGeometry.crossPolytopeCode d (Fin.castLE hn_hi i)
  have hcp := InnerProductGeometry.isSphericalCode_crossPolytopeCode d
  have hY₀_cfg : IsSphericalConfig Y₀ := fun i ↦ hcp.norm_eq_one (Fin.castLE hn_hi i)
  have hY₀_le : sphericalMaxInner Y₀ ≤ 0 := by
    rw [sphericalMaxInner_le_iff hn2 Y₀ 0]
    intro i j hij
    have hle := hcp.inner_le_cos ((Fin.castLE_injective hn_hi).ne hij)
    rwa [Real.cos_pi_div_two] at hle
  have hα_le : sphericalMaxInner X ≤ 0 := (hX.2 Y₀ hY₀_cfg).trans hY₀_le
  have hα_nonneg : 0 ≤ sphericalMaxInner X := zero_le_sphericalMaxInner_of_cfg hd hn_lo hX.1
  have halpha : sphericalMaxInner X = 0 := le_antisymm hα_le hα_nonneg
  exact no_tammes_rattlers hd hn_lo hn_hi hX.1 halpha

/-- Non-vacuity witness for the orthoplex structure and rattler-free theorems: for
`(d, n) = (2, 4)`, the 2-dimensional cross-polytope `InnerProductGeometry.crossPolytopeCode 2`
satisfies `IsSphericalConfig`, `sphericalMaxInner = 0`, `IsSphericalCodeMin`, and has no Tammes
rattlers. -/
theorem exists_orthoplexStructure_witness :
    ∃ X : Fin 4 → EuclideanSpace ℝ (Fin 2),
      IsSphericalConfig X ∧ sphericalMaxInner X = 0 ∧ IsSphericalCodeMin X ∧
        ∀ j : Fin 4, ¬ IsTammesRattler X j := by
  let X : Fin 4 → EuclideanSpace ℝ (Fin 2) := InnerProductGeometry.crossPolytopeCode 2
  have hcp := InnerProductGeometry.isSphericalCode_crossPolytopeCode 2
  have hX_cfg : IsSphericalConfig X := fun j ↦ hcp.norm_eq_one j
  have hX_le : sphericalMaxInner X ≤ 0 := by
    rw [sphericalMaxInner_le_iff (by decide) X 0]
    intro i j hij
    have hle := hcp.inner_le_cos hij
    rwa [Real.cos_pi_div_two] at hle
  have hX_nonneg : 0 ≤ sphericalMaxInner X :=
    zero_le_sphericalMaxInner_of_cfg (by decide) (by decide) hX_cfg
  have hX_α : sphericalMaxInner X = 0 := le_antisymm hX_le hX_nonneg
  have hX_min : IsSphericalCodeMin X :=
    ⟨hX_cfg, fun Y hY ↦ hX_α ▸ zero_le_sphericalMaxInner_of_cfg (by decide) (by decide) hY⟩
  exact ⟨X, hX_cfg, hX_α, hX_min,
    isSphericalCodeMin_no_tammes_rattlers (by decide) (by decide) (by decide) hX_min⟩

/-! ### Existence of Origin-Centered Regular Simplices in Subspaces -/

/-- For any $k \ge 2$ and any subspace $U \subseteq \mathbb{R}^d$ with $\dim U + 1 \ge k$, there
exist $k$ unit vectors in $U$ forming the vertices of a $k$-point origin-centered regular simplex
(pairwise inner products equal to $-1/(k - 1)$). -/
theorem exists_originRegularSimplex_in_subspace {d k : ℕ} (hk : 2 ≤ k)
    (U : Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (hU : k ≤ Module.finrank ℝ U + 1) :
    ∃ y : Fin k → EuclideanSpace ℝ (Fin d),
      (∀ i : Fin k, y i ∈ U) ∧
      (∀ i : Fin k, ‖y i‖ = 1) ∧
      (∀ i j : Fin k, i ≠ j → ⟪y i, y j⟫_ℝ = -((k - 1 : ℕ) : ℝ)⁻¹) := by
  let e : Fin k → EuclideanSpace ℝ (Fin k) := EuclideanSpace.basisFun (Fin k) ℝ
  have he_coord : ∀ i a : Fin k, e i a = if i = a then (1 : ℝ) else 0 := by
    intro i a
    simp [e, EuclideanSpace.basisFun_apply, eq_comm]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let mean : EuclideanSpace ℝ (Fin k) := ((k : ℝ)⁻¹) • ∑ i : Fin k, e i
  have hmean_coord : ∀ a : Fin k, mean a = (k : ℝ)⁻¹ := by
    intro a
    have hsum_coord : (∑ i : Fin k, e i) a = ∑ i : Fin k, e i a := by
      simp
    simp only [mean, PiLp.smul_apply, smul_eq_mul, hsum_coord, he_coord]
    simp
  let w : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ e i - mean
  have hw_coord : ∀ i a : Fin k, w i a = (if i = a then (1 : ℝ) else 0) - (k : ℝ)⁻¹ := by
    intro i a
    simp [w, he_coord, hmean_coord]
  have hw_inner : ∀ i j : Fin k, ⟪w i, w j⟫_ℝ = (if i = j then (1 : ℝ) else 0) - (k : ℝ)⁻¹ := by
    intro i j
    rw [PiLp.inner_apply]
    have hterm : ∀ a : Fin k, ⟪w i a, w j a⟫_ℝ =
        ((if i = a then (1 : ℝ) else 0) * (if j = a then 1 else 0)) -
          (k : ℝ)⁻¹ * (if i = a then 1 else 0) -
          (k : ℝ)⁻¹ * (if j = a then 1 else 0) + (k : ℝ)⁻¹ * (k : ℝ)⁻¹ := by
      intro a
      simp only [RCLike.inner_apply, conj_trivial, hw_coord]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum1 : (∑ a : Fin k, (if i = a then (1 : ℝ) else 0) * (if j = a then 1 else 0)) =
        if i = j then (1 : ℝ) else 0 := by
      rw [Finset.sum_eq_single i]
      · simp [eq_comm]
      · intro a _ hai
        simp [Ne.symm hai]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hsum2 : (∑ a : Fin k, if i = a then (1 : ℝ) else 0) = 1 := by simp
    have hsum3 : (∑ a : Fin k, if j = a then (1 : ℝ) else 0) = 1 := by simp
    rw [hsum1, hsum2, hsum3]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hk1_le : 1 ≤ k := by omega
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1_le, Nat.cast_one]
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  let scale : ℝ := Real.sqrt ((k : ℝ) / ((k : ℝ) - 1))
  have hscale_sq : scale ^ 2 = (k : ℝ) / ((k : ℝ) - 1) :=
    Real.sq_sqrt (div_nonneg hk_pos.le hk1_pos.le)
  let v : Fin k → EuclideanSpace ℝ (Fin k) := fun i ↦ scale • w i
  have hv_norm : ∀ i : Fin k, ‖v i‖ = 1 := by
    intro i
    have hsq : ‖v i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [hw_inner i i]
      simp only [ite_true]
      calc scale * (scale * (1 - (k : ℝ)⁻¹))
          = scale ^ 2 * (1 - (k : ℝ)⁻¹) := by ring
        _ = ((k : ℝ) / ((k : ℝ) - 1)) * (1 - (k : ℝ)⁻¹) := by rw [hscale_sq]
        _ = 1 := by
            have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
            field_simp
    nlinarith [norm_nonneg (v i)]
  have hv_inner : ∀ i j : Fin k, i ≠ j → ⟪v i, v j⟫_ℝ = -((k - 1 : ℕ) : ℝ)⁻¹ := by
    intro i j hij
    simp only [v, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hw_inner i j, ite_eq_right_iff.mpr fun h ↦ absurd h hij, hk1_cast]
    calc scale * (scale * (0 - (k : ℝ)⁻¹))
        = -(scale ^ 2 * (k : ℝ)⁻¹) := by ring
      _ = -(((k : ℝ) / ((k : ℝ) - 1)) * (k : ℝ)⁻¹) := by rw [hscale_sq]
      _ = -((k : ℝ) - 1)⁻¹ := by
          have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
          field_simp
  let sumLin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ∑ a : Fin k, z a
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Finset.mul_sum] }
  let H : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := LinearMap.ker sumLin
  have hv_mem : ∀ i : Fin k, v i ∈ H := by
    intro i
    rw [LinearMap.mem_ker]
    simp only [sumLin, LinearMap.coe_mk, AddHom.coe_mk, v, PiLp.smul_apply, smul_eq_mul,
      ← Finset.mul_sum, hw_coord, Finset.sum_sub_distrib]
    simp [mul_inv_cancel₀ hk_ne]
  have hsumLin_range : LinearMap.range sumLin = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • e ⟨0, by omega⟩, ?_⟩
    simp [sumLin, he_coord]
  have hH_dim : Module.finrank ℝ H = k - 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker sumLin
    rw [hsumLin_range, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrk
    change 1 + Module.finrank ℝ H = k at hrk
    omega
  let bH := stdOrthonormalBasis ℝ H
  let bU := stdOrthonormalBasis ℝ U
  let emb : Fin (Module.finrank ℝ H) ↪ Fin (Module.finrank ℝ U) :=
    ⟨Fin.castLE (by omega), fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  let φ : H → U := fun z ↦ ∑ m : Fin (Module.finrank ℝ H), (bH.repr z m) • bU (emb m)
  have hφ_inner : ∀ z₁ z₂ : H, ⟪φ z₁, φ z₂⟫_ℝ = ⟪z₁, z₂⟫_ℝ := by
    intro z₁ z₂
    have hL : ⟪φ z₁, φ z₂⟫_ℝ = ∑ m : Fin (Module.finrank ℝ H), (bH.repr z₁ m) * (bH.repr z₂ m) := by
      simp only [φ, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · rw [real_inner_self_eq_norm_sq, bU.orthonormal.1 (emb m), one_pow, mul_one, mul_comm]
      · intro m' _ hm'm
        have hne_emb : emb m' ≠ emb m := fun h ↦ hm'm (emb.injective h)
        rw [bU.orthonormal.2 hne_emb, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    have hR : ⟪z₁, z₂⟫_ℝ = ∑ m : Fin (Module.finrank ℝ H), (bH.repr z₁ m) * (bH.repr z₂ m) := by
      conv_lhs => rw [← bH.sum_repr z₁, ← bH.sum_repr z₂]
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · rw [real_inner_self_eq_norm_sq, bH.orthonormal.1 m, one_pow, mul_one, mul_comm]
      · intro m' _ hm'm
        rw [bH.orthonormal.2 hm'm, mul_zero]
      · intro hm
        exact absurd (Finset.mem_univ m) hm
    rw [hL, hR]
  refine ⟨fun i ↦ (φ ⟨v i, hv_mem i⟩).1, fun i ↦ (φ ⟨v i, hv_mem i⟩).2,
    fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · have hsq : ‖(φ ⟨v i, hv_mem i⟩).1‖ ^ 2 = 1 := by
      have hnorm_eq : ‖(φ ⟨v i, hv_mem i⟩).1‖ = ‖φ ⟨v i, hv_mem i⟩‖ := rfl
      rw [hnorm_eq, ← real_inner_self_eq_norm_sq, hφ_inner]
      change ⟪v i, v i⟫_ℝ = 1
      rw [real_inner_self_eq_norm_sq, hv_norm i, one_pow]
    nlinarith [norm_nonneg (φ ⟨v i, hv_mem i⟩).1]
  · change ⟪φ ⟨v i, hv_mem i⟩, φ ⟨v j, hv_mem j⟩⟫_ℝ = -((k - 1 : ℕ) : ℝ)⁻¹
    rw [hφ_inner]
    exact hv_inner i j hij

end

end Papers.arxiv_2603_20587
