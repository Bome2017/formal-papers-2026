module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import Papers.arxiv_2607_16890.Preliminaries
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
import Mathlib.FieldTheory.Finiteness

/-!
# Subspace Expansion, Subspace Products, and $\mathcal{X}^{-1}\mathcal{X}$ Cardinality Bounds

Formalization of subspace expansion, subspace products, dimension bounds, bad reduction multipliers,
and Appendix A.3 structure and cardinality bounds for $\mathcal{X}^{-1}\mathcal{X}$ from Ermes
Franch, Chunlei Li, and Angelica Piccirillo, *"Decoding Desarguesian spread codes beyond half
minimum distance"* (`arXiv:2607.16890v1`).

## Main declarations

* `expandSubspace`, `mulSubspace`, `expandSubspace_snoc`, `expandSubspace_eq_mulSubspace_span`,
  `finrank_expandSubspace_le_mul`, `finrank_mulSubspace_le_mul`, `finrank_mulSubspace_le_min`,
  `finrank_expandSubspace_le_min`, `finrank_expandSubspace_sup_le_min`, `min_expansion_dim_bound`,
  `min_expansion_dim_bound_iff_div_le`, `IsOptimalExpansion`.
* `invMulSet`, `mulInvSet`, `not_disjoint_scaledSubspace_iff_mem_invMulSet`,
  `finrank_sup_scaledSubspace_eq_two_mul_iff_notMem_invMulSet`, `invMulSet_eq_biUnion`,
  `invMulSet_sdiff_mul_sub_one_bounds`, `ncard_invMulSet_mul_sub_one_le`, `ncard_invMulSet_le`,
  `ncard_invMulSet_mul_sub_one_le_expanded`, `invMulSet_eq_range_algebraMap_of_finrank_eq_one`,
  `le_finrank_inf_scaledSubspace_of_mem_iInf`, `le_finrank_inf_scaledSubspace_iff_exists`,
  `invMulSet_toSubmodule`, `finrank_mulSubspace_span_pair_eq_two_mul_iff`,
  `ncard_diff_invMulSet_ge`, `ncard_diff_invMulSet_prob_ge`,
  `scaledSubspace_le_inf_scaledSubspace_mulSubspace`.

## Source correspondence

* `Decoding.tex`: Definition 5 (lines 42–59), Eq. (1)–(2)
  (`\label{eq: dim_exp}`, lines 79–107),
  and bad reduction retention (lines 394–406).
* `Appendix.tex`: Lemma 6 (`\label{lm:XX_inv}`, lines 238–267) and lines 268–306.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Expanding function and subspace product -/

section ExpandAndMulSubspace
variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- Expanded subspace $f_{\mathrm{exp}}(V, x) = \bigsqcup_i x_i V$. -/
def expandSubspace (V : Submodule F E) (x : ι → E) : Submodule F E :=
  ⨆ i, scaledSubspace F (x i) V
variable (F) in
/-- Definitional characterization of `expandSubspace`. -/
lemma expandSubspace_def (V : Submodule F E) (x : ι → E) :
    expandSubspace F V x = ⨆ i, scaledSubspace F (x i) V := by rfl
@[simp, grind =] lemma mem_expandSubspace_iff {V : Submodule F E} {x : ι → E} {z : E} :
    z ∈ expandSubspace F V x ↔ z ∈ ⨆ i, scaledSubspace F (x i) V := by rfl
lemma le_expandSubspace (V : Submodule F E) (x : ι → E) (i : ι) :
    scaledSubspace F (x i) V ≤ expandSubspace F V x := le_iSup (fun j ↦ scaledSubspace F (x j) V) i
lemma expandSubspace_sup (V₁ V₂ : Submodule F E) (x : ι → E) :
    expandSubspace F (V₁ ⊔ V₂) x = expandSubspace F V₁ x ⊔ expandSubspace F V₂ x := by
  simp_rw [expandSubspace_def, scaledSubspace_sup, iSup_sup_eq]
lemma expandSubspace_mono {V₁ V₂ : Submodule F E} (h : V₁ ≤ V₂) (x : ι → E) :
    expandSubspace F V₁ x ≤ expandSubspace F V₂ x := iSup_mono fun i ↦ scaledSubspace_mono (x i) h
@[simp, grind =] lemma expandSubspace_bot (x : ι → E) :
    expandSubspace F (⊥ : Submodule F E) x = ⊥ := by simp [expandSubspace_def]
/-- Appending a multiplier $y$ to $x : \mathrm{Fin}\,\alpha \to E$ adjoins $y B$. -/
lemma expandSubspace_snoc {α : ℕ} (B : Submodule F E) (x : Fin α → E) (y : E) :
    expandSubspace F B (Fin.snoc x y) = expandSubspace F B x ⊔ scaledSubspace F y B := by
  simp_rw [expandSubspace_def]
  refine le_antisymm
    (iSup_le fun i ↦ i.lastCases (by simp) fun j ↦ by
      simpa using le_sup_of_le_left (le_iSup (fun k ↦ scaledSubspace F (x k) B) j))
    (sup_le
      (iSup_le fun j ↦ by
        have h := le_iSup (fun i ↦ scaledSubspace F (Fin.snoc x y i) B) j.castSucc
        simpa only [Fin.snoc_castSucc] using h)
      (by
        have h := le_iSup (fun i ↦ scaledSubspace F (Fin.snoc x y i) B) (Fin.last α)
        simpa only [Fin.snoc_last] using h))

/-- Product subspace $U \cdot X = \mathrm{span}_F\{u x \mid u \in U, x \in X\}$. -/
def mulSubspace (U X : Submodule F E) : Submodule F E :=
  Submodule.span F (Set.image2 (· * ·) (U : Set E) (X : Set E))
/-- Definitional characterization of `mulSubspace`. -/
lemma mulSubspace_def (U X : Submodule F E) :
    mulSubspace U X = Submodule.span F (Set.image2 (· * ·) (U : Set E) (X : Set E)) := by rfl
lemma mul_mem_mulSubspace {U X : Submodule F E} {u x : E} (hu : u ∈ U) (hx : x ∈ X) :
    u * x ∈ mulSubspace U X := Submodule.subset_span (Set.mem_image2_of_mem hu hx)
lemma mulSubspace_le_iff {U X W : Submodule F E} :
    mulSubspace U X ≤ W ↔ ∀ u ∈ U, ∀ x ∈ X, u * x ∈ W := by
  rw [mulSubspace_def, Submodule.span_le, Set.image2_subset_iff]; rfl
lemma scaledSubspace_le_mulSubspace_right {U X : Submodule F E} {x : E} (hx : x ∈ X) :
    scaledSubspace F x U ≤ mulSubspace U X := fun _ hz ↦ by
  rcases mem_scaledSubspace_iff.mp hz with ⟨u, hu, rfl⟩
  rw [mul_comm]; exact mul_mem_mulSubspace hu hx
lemma scaledSubspace_le_mulSubspace_left {U X : Submodule F E} {u : E} (hu : u ∈ U) :
    scaledSubspace F u X ≤ mulSubspace U X := fun _ hz ↦ by
  rcases mem_scaledSubspace_iff.mp hz with ⟨x, hx, rfl⟩; exact mul_mem_mulSubspace hu hx
lemma mulSubspace_comm (A B : Submodule F E) : mulSubspace A B = mulSubspace B A := by
  rw [mulSubspace_def, mulSubspace_def, Set.image2_swap]; simp_rw [mul_comm]
lemma mulSubspace_assoc (A B C : Submodule F E) :
    mulSubspace (mulSubspace A B) C = mulSubspace A (mulSubspace B C) := by
  refine le_antisymm (mulSubspace_le_iff.mpr fun _ hab c hc ↦
    (mulSubspace_le_iff.mpr fun a ha b hb ↦ Submodule.mem_comap.mpr (by
      simpa [mul_assoc] using mul_mem_mulSubspace ha (mul_mem_mulSubspace hb hc)) :
      mulSubspace A B ≤ (mulSubspace A (mulSubspace B C)).comap (LinearMap.mulRight F c)) hab)
    (mulSubspace_le_iff.mpr fun a ha _ hbc ↦ (mulSubspace_le_iff.mpr fun b hb c hc ↦
      Submodule.mem_comap.mpr (by
        simpa [mul_assoc] using mul_mem_mulSubspace (mul_mem_mulSubspace ha hb) hc) :
      mulSubspace B C ≤ (mulSubspace (mulSubspace A B) C).comap (LinearMap.mulLeft F a)) hbc)
lemma mulSubspace_mono {U₁ U₂ X₁ X₂ : Submodule F E} (hU : U₁ ≤ U₂) (hX : X₁ ≤ X₂) :
    mulSubspace U₁ X₁ ≤ mulSubspace U₂ X₂ :=
  mulSubspace_le_iff.mpr fun _ hu _ hx ↦ mul_mem_mulSubspace (hU hu) (hX hx)
lemma mulSubspace_sup_left (U₁ U₂ X : Submodule F E) :
    mulSubspace (U₁ ⊔ U₂) X = mulSubspace U₁ X ⊔ mulSubspace U₂ X := by
  refine le_antisymm (mulSubspace_le_iff.mpr fun u hu x hx ↦ ?_)
    (sup_le (mulSubspace_mono le_sup_left le_rfl) (mulSubspace_mono le_sup_right le_rfl))
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩; rw [add_mul]
  exact Submodule.add_mem_sup (mul_mem_mulSubspace hu₁ hx) (mul_mem_mulSubspace hu₂ hx)
lemma mulSubspace_sup_right (U X₁ X₂ : Submodule F E) :
    mulSubspace U (X₁ ⊔ X₂) = mulSubspace U X₁ ⊔ mulSubspace U X₂ := by
  rw [mulSubspace_comm, mulSubspace_sup_left, mulSubspace_comm X₁ U, mulSubspace_comm X₂ U]
@[simp, grind =] lemma mulSubspace_bot_left (X : Submodule F E) :
    mulSubspace (⊥ : Submodule F E) X = ⊥ := by
  rw [eq_bot_iff, mulSubspace_le_iff]; rintro u (rfl : u = 0) x _; simp
@[simp, grind =] lemma mulSubspace_bot_right (U : Submodule F E) :
    mulSubspace U (⊥ : Submodule F E) = ⊥ := by rw [mulSubspace_comm, mulSubspace_bot_left]
lemma scaledSubspace_mulSubspace_left (a : E) (U X : Submodule F E) :
    mulSubspace (scaledSubspace F a U) X = scaledSubspace F a (mulSubspace U X) := by
  refine le_antisymm (mulSubspace_le_iff.mpr fun _ hz x hx ↦ ?_) fun _ hz ↦ ?_
  · rcases mem_scaledSubspace_iff.mp hz with ⟨u, hu, rfl⟩
    rw [mul_assoc]; exact mem_scaledSubspace_iff.mpr ⟨u * x, mul_mem_mulSubspace hu hx, rfl⟩
  · rcases mem_scaledSubspace_iff.mp hz with ⟨w, hw, rfl⟩
    exact (mulSubspace_le_iff.mpr fun u hu x hx ↦ Submodule.mem_comap.mpr (by
      simpa [mul_assoc] using mul_mem_mulSubspace (mem_scaledSubspace_iff.mpr ⟨u, hu, rfl⟩) hx) :
      mulSubspace U X ≤ (mulSubspace (scaledSubspace F a U) X).comap (LinearMap.mulLeft F a)) hw
lemma scaledSubspace_mulSubspace_right (a : E) (U X : Submodule F E) :
    mulSubspace U (scaledSubspace F a X) = scaledSubspace F a (mulSubspace U X) := by
  rw [mulSubspace_comm, scaledSubspace_mulSubspace_left, mulSubspace_comm]
lemma mulSubspace_span_singleton_right (U : Submodule F E) (x : E) :
    mulSubspace U (Submodule.span F {x}) = scaledSubspace F x U := by
  refine le_antisymm (mulSubspace_le_iff.mpr fun u hu _ hy ↦ ?_)
    (scaledSubspace_le_mulSubspace_right (Submodule.subset_span rfl))
  rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩; rw [Algebra.mul_smul_comm, mul_comm u x]
  exact Submodule.smul_mem _ c (mem_scaledSubspace_iff.mpr ⟨u, hu, rfl⟩)
lemma mulSubspace_span_singleton_left (u : E) (X : Submodule F E) :
    mulSubspace (Submodule.span F {u}) X = scaledSubspace F u X := by
  rw [mulSubspace_comm, mulSubspace_span_singleton_right]
/-- The expansion $f_{\mathrm{exp}}(V, x)$ equals $V \cdot \mathrm{span}_F(\mathrm{range}\,x)$. -/
theorem expandSubspace_eq_mulSubspace_span (V : Submodule F E) (x : ι → E) :
    expandSubspace F V x = mulSubspace V (Submodule.span F (Set.range x)) := by
  refine le_antisymm (iSup_le fun i ↦
    scaledSubspace_le_mulSubspace_right (Submodule.subset_span (Set.mem_range_self i)))
    (mulSubspace_le_iff.mpr fun v hv z hz ↦ (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; refine Submodule.mem_comap.mpr ?_
      simpa [mul_comm] using le_expandSubspace V x i (mem_scaledSubspace_iff.mpr ⟨v, hv, rfl⟩)) :
      Submodule.span F (Set.range x) ≤ (expandSubspace F V x).comap (LinearMap.mulLeft F v)) hz)
lemma expandSubspace_le_scaledSubspace_toSubmodule {K : IntermediateField F E} {a : E}
    {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) {x : ι → E}
    (hx : ∀ i, x i ∈ K) : expandSubspace F U x ≤ scaledSubspace F a K.toSubmodule :=
  iSup_le fun i ↦ scaledSubspace_le_scaledSubspace_toSubmodule hU (hx i)
lemma expandSubspace_scaledSubspace_toSubmodule_eq [Nonempty ι] {K : IntermediateField F E}
    (a : E) {x : ι → E} (hx : ∀ i, x i ∈ K ∧ x i ≠ 0) :
    expandSubspace F (scaledSubspace F a K.toSubmodule) x = scaledSubspace F a K.toSubmodule := by
  refine le_antisymm (expandSubspace_le_scaledSubspace_toSubmodule le_rfl fun i ↦ (hx i).1) ?_
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (⟨x i₀, (hx i₀).1⟩ : K) ≠ 0 := fun h ↦ (hx i₀).2 (congrArg Subtype.val h)
  simpa [← scaledSubspace_mul, mul_comm (x i₀) a, scaledSubspace_mul_toSubmodule a hne] using
    le_expandSubspace (scaledSubspace F a K.toSubmodule) x i₀
lemma mulSubspace_le_scaledSubspace_toSubmodule {K : IntermediateField F E} {a : E}
    {U X : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule) (hX : X ≤ K.toSubmodule) :
    mulSubspace U X ≤ scaledSubspace F a K.toSubmodule :=
  mulSubspace_le_iff.mpr fun u hu _ hx ↦ by
    rw [mul_comm]; exact scaledSubspace_le_scaledSubspace_toSubmodule hU (hX hx)
      (mem_scaledSubspace_iff.mpr ⟨u, hu, rfl⟩)
/-- Over a finite index type $\iota$, $\dim_F(f_{\mathrm{exp}}(U, x)) \le |\iota| \dim_F U$. -/
theorem finrank_expandSubspace_le_mul [FiniteDimensional F E] [Fintype ι] (U : Submodule F E)
    (x : ι → E) :
    Module.finrank F (expandSubspace F U x) ≤ Fintype.card ι * Module.finrank F U := by
  classical
  rw [show expandSubspace F U x = Finset.univ.sup (fun i ↦ scaledSubspace F (x i) U) by
    rw [Finset.sup_univ_eq_iSup, expandSubspace_def], ← Finset.card_univ]
  suffices h : ∀ s : Finset ι,
      Module.finrank F ↥(s.sup fun i ↦ scaledSubspace F (x i) U) ≤ s.card * Module.finrank F U
    from h Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, add_mul, one_mul]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (scaledSubspace F (x i) U)
      (s.sup fun j ↦ scaledSubspace F (x j) U)
    have h2 := Submodule.finrank_map_le (LinearMap.mulLeft F (x i)) U
    rw [← scaledSubspace_def F (x i) U] at h2; omega
/-- The dimension of $A \cdot B$ is at most $\dim_F A \cdot \dim_F B$. -/
theorem finrank_mulSubspace_le_mul [FiniteDimensional F E] (A B : Submodule F E) :
    Module.finrank F (mulSubspace A B) ≤ Module.finrank F A * Module.finrank F B := by
  let bB := Module.finBasis F B
  have hspan : Submodule.span F (Set.range (fun i ↦ (bB i : E))) = B := by
    have h1 := congrArg (Submodule.map B.subtype) bB.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h1
    simpa [← Set.range_comp, Function.comp_def] using h1
  rw [show mulSubspace A B = expandSubspace F A (fun i ↦ (bB i : E)) by
    rw [expandSubspace_eq_mulSubspace_span, hspan], mul_comm]
  simpa using finrank_expandSubspace_le_mul A (fun i ↦ (bB i : E))
/-- The dimension of $A \cdot B$ is at most $\min(\dim_F A \cdot \dim_F B, \dim_F E)$. -/
theorem finrank_mulSubspace_le_min [FiniteDimensional F E] (A B : Submodule F E) :
    Module.finrank F (mulSubspace A B) ≤
      min (Module.finrank F A * Module.finrank F B) (Module.finrank F E) :=
  le_min (finrank_mulSubspace_le_mul A B) (Submodule.finrank_le _)
/-- For $U \le a K$ ($a \neq 0$) and $x : \mathrm{Fin}\,s \to E$ in $K$,
$\dim_F(f_{\mathrm{exp}}(U, x)) \le \min(s \dim_F U, \dim_F K)$. -/
theorem finrank_expandSubspace_le_min [FiniteDimensional F E] {K : IntermediateField F E}
    {a : E} (ha : a ≠ 0) {U : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    {s : ℕ} (x : Fin s → E) (hx : ∀ i, x i ∈ K) :
    Module.finrank F (expandSubspace F U x) ≤ min (s * Module.finrank F U) (Module.finrank F K) :=
  le_min (by simpa using finrank_expandSubspace_le_mul U x)
    ((finrank_scaledSubspace_toSubmodule (K := K) ha) ▸
      Submodule.finrank_mono (expandSubspace_le_scaledSubspace_toSubmodule hU hx))
/-- For $U \sqcup B$ with $U \le a K$ ($a \neq 0$) and $x : \mathrm{Fin}\,s \to E$ in $K$,
$\dim_F(f_{\mathrm{exp}}(U \sqcup B, x)) \le
\min(s \dim_F B + \dim_F K, \min(s \dim_F B + s \dim_F U, \dim_F E))$. -/
theorem finrank_expandSubspace_sup_le_min [FiniteDimensional F E] {K : IntermediateField F E}
    {a : E} (ha : a ≠ 0) {U B : Submodule F E} (hU : U ≤ scaledSubspace F a K.toSubmodule)
    {s : ℕ} (x : Fin s → E) (hx : ∀ i, x i ∈ K) :
    Module.finrank F (expandSubspace F (U ⊔ B) x) ≤
      min (s * Module.finrank F B + Module.finrank F K)
        (min (s * Module.finrank F B + s * Module.finrank F U) (Module.finrank F E)) := by
  rw [expandSubspace_sup]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (expandSubspace F U x) (expandSubspace F B x)
  have h2 := finrank_expandSubspace_le_min ha hU x hx
  have h3 : Module.finrank F (expandSubspace F B x) ≤ s * Module.finrank F B := by
    simpa using finrank_expandSubspace_le_mul B x
  have h4 := Submodule.finrank_le (expandSubspace F U x ⊔ expandSubspace F B x); omega
/-- Threshold split for $\min(s t + k, s t + s(k - d))$ at $k \le s(k - d)$. -/
theorem min_expansion_dim_bound (s t k d : ℕ) :
    min (s * t + k) (s * t + s * (k - d)) =
      if k ≤ s * (k - d) then s * t + k else s * t + s * (k - d) := by split_ifs <;> omega
/-- When $d < k$, $k \le s(k - d)$ is equivalent to $\frac{k}{k - d} \le s$ over $\mathbb{Q}$. -/
theorem min_expansion_dim_bound_iff_div_le {s k d : ℕ} (hd : d < k) :
    ((k : ℚ) / ((k - d : ℕ) : ℚ) ≤ (s : ℚ)) ↔ k ≤ s * (k - d) := by
  rw [div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hd)]; exact_mod_cast Iff.rfl
/-- An expansion $f_{\mathrm{exp}}(U, x)$ of length $s$ relative to $K$ is *optimal* if its
$F$-dimension attains $\min(s \dim_F U, \dim_F K)$. -/
def IsOptimalExpansion (K : IntermediateField F E) (U : Submodule F E) {s : ℕ}
    (x : Fin s → E) : Prop :=
  Module.finrank F (expandSubspace F U x) = min (s * Module.finrank F U) (Module.finrank F K)
/-- Definitional characterization of `IsOptimalExpansion`. -/
lemma isOptimalExpansion_def (K : IntermediateField F E) (U : Submodule F E) {s : ℕ}
    (x : Fin s → E) : IsOptimalExpansion K U x ↔
      Module.finrank F (expandSubspace F U x) = min (s * Module.finrank F U) (Module.finrank F K) :=
  by rfl
@[simp, grind =] lemma isOptimalExpansion_iff {K : IntermediateField F E} {U : Submodule F E}
    {s : ℕ} {x : Fin s → E} : IsOptimalExpansion K U x ↔
      Module.finrank F (expandSubspace F U x) = min (s * Module.finrank F U) (Module.finrank F K) :=
  by rfl
end ExpandAndMulSubspace

/-! ### 2. Structure and cardinality of $\mathcal{X}^{-1}\mathcal{X}$ -/

section InvMulSet
variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma ncard_submodule_coe [Finite F] [FiniteDimensional F E] (W : Submodule F E) :
    (W : Set E).ncard = Nat.card F ^ Module.finrank F W := by
  have : Finite E := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype E; classical
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Module.card_eq_pow_finrank (K := F) (V := W)
private lemma one_le_finrank_of_ne_bot [FiniteDimensional F E] {W : Submodule F E} (hW : W ≠ ⊥) :
    1 ≤ Module.finrank F W := Nat.succ_le_of_lt (by
  rw [← finrank_bot F E]; exact Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hW))

/-- Left quotient set $\mathcal{X}^{-1}\mathcal{X} = \{x_1^{-1} x_2 \mid x_1, x_2 \in X,
x_1 \neq 0\}$. -/
def invMulSet (X : Submodule F E) : Set E := {z | ∃ x₁ ∈ X, x₁ ≠ 0 ∧ ∃ x₂ ∈ X, z = x₁⁻¹ * x₂}
/-- Definitional characterization of `invMulSet`. -/
lemma invMulSet_def (X : Submodule F E) :
    invMulSet X = {z | ∃ x₁ ∈ X, x₁ ≠ 0 ∧ ∃ x₂ ∈ X, z = x₁⁻¹ * x₂} := by rfl
@[simp, grind =] lemma mem_invMulSet_iff {X : Submodule F E} {z : E} :
    z ∈ invMulSet X ↔ ∃ x₁ ∈ X, x₁ ≠ 0 ∧ ∃ x₂ ∈ X, z = x₁⁻¹ * x₂ := by rfl
@[simp, grind =] lemma invMulSet_bot : invMulSet (⊥ : Submodule F E) = ∅ := by ext z; simp
/-- Right quotient set $\mathcal{X}\mathcal{X}^{-1} = \{x_1 x_2^{-1} \mid x_1, x_2 \in X,
x_2 \neq 0\}$. -/
def mulInvSet (X : Submodule F E) : Set E := {z | ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₂ ≠ 0 ∧ z = x₁ * x₂⁻¹}
/-- Definitional characterization of `mulInvSet`. -/
lemma mulInvSet_def (X : Submodule F E) :
    mulInvSet X = {z | ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₂ ≠ 0 ∧ z = x₁ * x₂⁻¹} := by rfl
@[simp, grind =] lemma mem_mulInvSet_iff {X : Submodule F E} {z : E} :
    z ∈ mulInvSet X ↔ ∃ x₁ ∈ X, ∃ x₂ ∈ X, x₂ ≠ 0 ∧ z = x₁ * x₂⁻¹ := by rfl
lemma mulInvSet_eq_invMulSet (X : Submodule F E) : mulInvSet X = invMulSet X := by
  ext z; simp only [mem_mulInvSet_iff, mem_invMulSet_iff]
  exact ⟨fun ⟨x₁, hx₁, x₂, hx₂, hx₂0, h⟩ ↦ ⟨x₂, hx₂, hx₂0, x₁, hx₁, h.trans (mul_comm _ _)⟩,
    fun ⟨x₁, hx₁, hx₁0, x₂, hx₂, h⟩ ↦ ⟨x₂, hx₂, x₁, hx₁, hx₁0, h.trans (mul_comm _ _)⟩⟩
lemma inv_mem_invMulSet {X : Submodule F E} {z : E} (hz : z ∈ invMulSet X) (hz0 : z ≠ 0) :
    z⁻¹ ∈ invMulSet X := by
  rcases mem_invMulSet_iff.mp hz with ⟨x₁, hx₁, _, x₂, hx₂, rfl⟩
  exact mem_invMulSet_iff.mpr
    ⟨x₂, hx₂, right_ne_zero_of_mul hz0, x₁, hx₁, by rw [mul_inv_rev, inv_inv]⟩
lemma inv_mem_invMulSet_iff {X : Submodule F E} {z : E} (hz0 : z ≠ 0) :
    z⁻¹ ∈ invMulSet X ↔ z ∈ invMulSet X :=
  ⟨fun h ↦ inv_inv z ▸ inv_mem_invMulSet h (inv_ne_zero hz0), fun h ↦ inv_mem_invMulSet h hz0⟩
/-- Union decomposition $\mathcal{X}^{-1}\mathcal{X} = \bigcup_{x \in \mathcal{X} \setminus \{0\}}
x^{-1}\mathcal{X}$. -/
theorem invMulSet_eq_biUnion (X : Submodule F E) :
    invMulSet X = ⋃ (x ∈ X) (_ : x ≠ 0), (scaledSubspace F x⁻¹ X : Set E) := by
  ext z; simp only [mem_invMulSet_iff, Set.mem_iUnion, SetLike.mem_coe, mem_scaledSubspace_iff]
  exact ⟨fun ⟨x₁, hx₁, hx₁0, x₂, hx₂, h⟩ ↦ ⟨x₁, hx₁, hx₁0, x₂, hx₂, h.symm⟩,
    fun ⟨x₁, hx₁, hx₁0, x₂, hx₂, h⟩ ↦ ⟨x₁, hx₁, hx₁0, x₂, hx₂, h.symm⟩⟩
lemma range_algebraMap_subset_scaledSubspace_inv {X : Submodule F E} {x : E} (hx : x ∈ X)
    (hx0 : x ≠ 0) : Set.range (algebraMap F E) ⊆ (scaledSubspace F x⁻¹ X : Set E) := by
  rintro _ ⟨c, rfl⟩; refine mem_scaledSubspace_iff.mpr ⟨c • x, X.smul_mem c hx, ?_⟩
  rw [Algebra.smul_def, mul_left_comm, inv_mul_cancel₀ hx0, mul_one]
lemma range_algebraMap_subset_invMulSet {X : Submodule F E} (hX : X ≠ ⊥) :
    Set.range (algebraMap F E) ⊆ invMulSet X := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX; rw [invMulSet_eq_biUnion]
  exact (range_algebraMap_subset_scaledSubspace_inv hx hx0).trans
    (Set.subset_iUnion₂_of_subset x hx (Set.subset_iUnion_of_subset hx0 Set.Subset.rfl))
/-- For $a \neq 0$, $X$ and $a X$ have nontrivial intersection iff
$a \in \mathcal{X}^{-1}\mathcal{X}$. -/
theorem not_disjoint_scaledSubspace_iff_mem_invMulSet {X : Submodule F E} {a : E} (ha : a ≠ 0) :
    ¬ Disjoint X (scaledSubspace F a X) ↔ a ∈ invMulSet X := by
  rw [Submodule.disjoint_def, mem_invMulSet_iff]; push Not
  refine ⟨fun ⟨x₂, hx₂, hax, hx₂0⟩ ↦ ?_, fun ⟨x₁, hx₁, hx₁0, x₂, hx₂, h⟩ ↦ ?_⟩
  · rcases mem_scaledSubspace_iff.mp hax with ⟨x₁, hx₁, rfl⟩
    exact ⟨x₁, hx₁, right_ne_zero_of_mul hx₂0, a * x₁, hx₂,
      by rw [mul_comm a x₁, inv_mul_cancel_left₀ (right_ne_zero_of_mul hx₂0)]⟩
  · subst h; refine ⟨x₂, hx₂, mem_scaledSubspace_iff.mpr ⟨x₁, hx₁, ?_⟩,
      fun hx₂0 ↦ ha (by rw [hx₂0, mul_zero])⟩
    rw [mul_right_comm, inv_mul_cancel₀ hx₁0, one_mul]
/-- For $a \neq 0$, $X$ and $a X$ are disjoint iff $a \notin \mathcal{X}^{-1}\mathcal{X}$. -/
theorem disjoint_scaledSubspace_iff_notMem_invMulSet {X : Submodule F E} {a : E} (ha : a ≠ 0) :
    Disjoint X (scaledSubspace F a X) ↔ a ∉ invMulSet X := by
  rw [← not_iff_not, not_not, not_disjoint_scaledSubspace_iff_mem_invMulSet ha]
/-- For $a \neq 0$, $\dim_F(X \sqcup a X) = 2 \dim_F X$ iff
$a \notin \mathcal{X}^{-1}\mathcal{X}$. -/
theorem finrank_sup_scaledSubspace_eq_two_mul_iff_notMem_invMulSet [FiniteDimensional F E]
    {X : Submodule F E} {a : E} (ha : a ≠ 0) :
    Module.finrank F ↥(X ⊔ scaledSubspace F a X) = 2 * Module.finrank F X ↔ a ∉ invMulSet X := by
  rw [← disjoint_scaledSubspace_iff_notMem_invMulSet ha, disjoint_iff, ← Submodule.finrank_eq_zero]
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X (scaledSubspace F a X)
  rw [finrank_scaledSubspace ha X] at hgrass; omega
lemma scaledSubspace_inv_smul_eq (X : Submodule F E) {x : E} {c : F} (hc : c ≠ 0) :
    scaledSubspace F (c • x)⁻¹ X = scaledSubspace F x⁻¹ X := by
  ext z; simp only [mem_scaledSubspace_iff, Algebra.smul_def, mul_inv_rev]
  refine ⟨fun ⟨w, hw, h⟩ ↦ ⟨c⁻¹ • w, X.smul_mem c⁻¹ hw, ?_⟩,
    fun ⟨w, hw, h⟩ ↦ ⟨c • w, X.smul_mem c hw, ?_⟩⟩
  · rw [← h, Algebra.smul_def, map_inv₀]; ring
  · have hcE : algebraMap F E c ≠ 0 := (map_ne_zero (algebraMap F E)).mpr hc
    rw [← h, Algebra.smul_def]
    calc x⁻¹ * (algebraMap F E c)⁻¹ * (algebraMap F E c * w)
        = (algebraMap F E c)⁻¹ * algebraMap F E c * (x⁻¹ * w) := by ring
      _ = x⁻¹ * w := by rw [inv_mul_cancel₀ hcE, one_mul]

/-- Double-counting bound and equality criterion for
$|\mathcal{X}^{-1}\mathcal{X} \setminus F| (q - 1) \le (q^d - 1)(q^d - q)$. -/
theorem invMulSet_sdiff_mul_sub_one_bounds [Finite F] [FiniteDimensional F E]
    (X : Submodule F E) :
    (invMulSet X \ Set.range (algebraMap F E)).ncard * (Nat.card F - 1) ≤
        (Nat.card F ^ Module.finrank F X - 1) * (Nat.card F ^ Module.finrank F X - Nat.card F) ∧
      ((∀ z ∈ invMulSet X \ Set.range (algebraMap F E), ∀ x₁ ∈ X, ∀ x₂ ∈ X,
          x₁ ≠ 0 → x₂ ≠ 0 → z ∈ scaledSubspace F x₁⁻¹ X → z ∈ scaledSubspace F x₂⁻¹ X →
          ¬ LinearIndependent F ![x₁, x₂]) →
        (invMulSet X \ Set.range (algebraMap F E)).ncard * (Nat.card F - 1) =
          (Nat.card F ^ Module.finrank F X - 1) *
            (Nat.card F ^ Module.finrank F X - Nat.card F)) := by
  have : Finite E := Module.finite_of_finite F
  cases nonempty_fintype F; cases nonempty_fintype E; classical
  set q := Fintype.card F; set d := Module.finrank F X
  have hq : Nat.card F = q := Nat.card_eq_fintype_card; rw [hq]
  let F₀ : Set E := Set.range (algebraMap F E)
  have hF₀ : F₀.ncard = q := by rw [Set.ncard_range_of_injective (algebraMap F E).injective, hq]
  let A : Finset E := (Finset.univ.filter (· ∈ X)).erase 0
  let B : Finset E := (Set.toFinite (invMulSet X \ F₀)).toFinset
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hA : A.card = q ^ d - 1 := by
    rw [Finset.card_erase_of_mem (by simp [X.zero_mem]), ← Fintype.card_subtype]
    exact congrArg (· - 1) (Module.card_eq_pow_finrank (K := F) (V := X))
  let T : E → Finset E := fun x ↦ Finset.univ.filter fun z : E ↦ z ∈ scaledSubspace F x⁻¹ X ∧ z ∉ F₀
  have hTB : ∀ x ∈ A, T x ⊆ B := fun x hx z hz ↦ by
    simp only [A, T, B, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.Finite.mem_toFinset, Set.mem_sdiff] at hx hz ⊢
    rw [invMulSet_eq_biUnion]
    exact ⟨Set.mem_iUnion₂_of_mem hx.2 (Set.mem_iUnion_of_mem hx.1 hz.1), hz.2⟩
  have hTc : ∀ x ∈ A, (T x).card = q ^ d - q := fun x hx ↦ by
    simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have h1 := Set.ncard_sdiff_add_ncard_of_subset
      (range_algebraMap_subset_scaledSubspace_inv hx.2 hx.1) (Set.toFinite _)
    have h2 : (scaledSubspace F x⁻¹ X : Set E).ncard = q ^ d := by
      rw [ncard_submodule_coe, hq, finrank_scaledSubspace (inv_ne_zero hx.1)]
    have h3 : ((scaledSubspace F x⁻¹ X : Set E) \ F₀).ncard = (T x).card := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]; congr 1; ext z; simp [T]
    rw [hF₀, h2, h3] at h1; omega
  have hsum : ∑ z ∈ B, (A.filter fun x ↦ z ∈ T x).card = (q ^ d - 1) * (q ^ d - q) := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]; simp_rw [← Finset.card_filter]
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hTB x hx), hTc x hx],
      Finset.sum_const, smul_eq_mul, hA]
  let L : E → Finset E := fun x₀ ↦ (Finset.univ.erase (0 : F)).image (· • x₀)
  have hLc : ∀ {x₀ : E}, x₀ ≠ 0 → (L x₀).card = q - 1 := fun hx₀ ↦ by
    rw [Finset.card_image_of_injective _ (smul_left_injective F hx₀),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hLsub : ∀ {x₀ x₂ : E}, x₀ ∈ X → x₀ ≠ 0 → x₂ ∈ X → x₀⁻¹ * x₂ ∉ F₀ →
      L x₀ ⊆ A.filter fun x ↦ x₀⁻¹ * x₂ ∈ T x := fun {x₀ x₂} hx₀ hx₀0 hx₂ hzF y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩; have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
    simp only [A, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨smul_ne_zero hc0 hx₀0, X.smul_mem c hx₀⟩,
      by rw [scaledSubspace_inv_smul_eq X hc0]; exact mem_scaledSubspace_iff.mpr ⟨x₂, hx₂, rfl⟩,
      hzF⟩
  have hge : ∀ z ∈ B, q - 1 ≤ (A.filter fun x ↦ z ∈ T x).card := fun z hz ↦ by
    have hz' := (Set.Finite.mem_toFinset _).mp hz
    rcases mem_invMulSet_iff.mp hz'.1 with ⟨x₀, hx₀, hx₀0, x₂, hx₂, rfl⟩
    exact (hLc hx₀0).symm.trans_le (Finset.card_le_card (hLsub hx₀ hx₀0 hx₂ hz'.2))
  refine ⟨by rw [← hsum, ← smul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hge,
    fun hdep ↦ ?_⟩
  rw [← hsum, ← smul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := (Set.Finite.mem_toFinset _).mp hz
  rcases mem_invMulSet_iff.mp hz'.1 with ⟨x₀, hx₀, hx₀0, x₂, hx₂, rfl⟩; rw [← hLc hx₀0]
  refine congrArg Finset.card (Finset.Subset.antisymm (hLsub hx₀ hx₀0 hx₂ hz'.2) fun x hx ↦ ?_)
  simp only [A, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hnot : ¬ ∀ c : F, c • x₀ ≠ x := fun hall ↦
    hdep _ hz' x₀ hx₀ x hx.1.2 hx₀0 hx.1.1 (mem_scaledSubspace_iff.mpr ⟨x₂, hx₂, rfl⟩) hx.2.1 <|
      LinearIndependent.pair_iff.mpr fun a₀ a₁ h ↦ by
        by_cases ha₁ : a₁ = 0
        · subst ha₁; simp only [zero_smul, add_zero, smul_eq_zero] at h
          exact ⟨h.resolve_right hx₀0, rfl⟩
        · refine (hall (-a₁⁻¹ * a₀) ?_).elim
          calc (-a₁⁻¹ * a₀) • x₀ = -a₁⁻¹ • (a₀ • x₀ + a₁ • x) + x := by
                rw [smul_add, smul_smul, smul_smul]; simp [ha₁]
            _ = x := by rw [h, smul_zero, zero_add]
  push Not at hnot; rcases hnot with ⟨c, rfl⟩
  exact Finset.mem_image.mpr ⟨c, Finset.mem_erase.mpr ⟨fun hc ↦ hx.1.1 (by simp [hc]),
    Finset.mem_univ _⟩, rfl⟩

/-- Cleared-denominator cardinality upper bound on $\mathcal{X}^{-1}\mathcal{X}$ for
$d = \dim_F X \ge 1$: $|\mathcal{X}^{-1}\mathcal{X}| (q - 1) \le (q^d - 1)(q^d - q) + q(q - 1)$. -/
theorem ncard_invMulSet_mul_sub_one_le [Finite F] [FiniteDimensional F E] {X : Submodule F E}
    (hd : 1 ≤ Module.finrank F X) :
    (invMulSet X).ncard * (Nat.card F - 1) ≤
      (Nat.card F ^ Module.finrank F X - 1) *
        (Nat.card F ^ Module.finrank F X - Nat.card F) + Nat.card F * (Nat.card F - 1) := by
  have : Finite E := Module.finite_of_finite F
  have hX_ne : X ≠ ⊥ := by rintro rfl; simp at hd
  rw [← Set.ncard_sdiff_add_ncard_of_subset (range_algebraMap_subset_invMulSet hX_ne)
    (Set.toFinite _), Set.ncard_range_of_injective (algebraMap F E).injective, add_mul]
  exact Nat.add_le_add_right (invMulSet_sdiff_mul_sub_one_bounds X).1 _
/-- Cardinality upper bound on $\mathcal{X}^{-1}\mathcal{X}$ for every subspace $X \le E$ of
dimension $d = \dim_F X$: $|\mathcal{X}^{-1}\mathcal{X}| \le \frac{q^d - 1}{q - 1}(q^d - q) + q$. -/
theorem ncard_invMulSet_le [Finite F] [FiniteDimensional F E] (X : Submodule F E) :
    (invMulSet X).ncard ≤
      (Nat.card F ^ Module.finrank F X - 1) / (Nat.card F - 1) *
        (Nat.card F ^ Module.finrank F X - Nat.card F) + Nat.card F := by
  by_cases hX : X = ⊥
  · subst hX; simp
  · have hq_pos : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
    have hdiv : (Nat.card F ^ Module.finrank F X - 1) / (Nat.card F - 1) * (Nat.card F - 1) =
        Nat.card F ^ Module.finrank F X - 1 := by
      rw [← qBinom_one_right_mul_sub_one (Nat.card F) (Module.finrank F X),
        Nat.mul_div_cancel _ hq_pos]
    exact Nat.le_of_mul_le_mul_right ((ncard_invMulSet_mul_sub_one_le
      (one_le_finrank_of_ne_bot hX)).trans_eq (by
        rw [add_mul, mul_right_comm _ (Nat.card F ^ Module.finrank F X - Nat.card F)
          (Nat.card F - 1), hdiv])) hq_pos
/-- Expanded polynomial form for $d = \dim_F X \ge 1$:
$|\mathcal{X}^{-1}\mathcal{X}| (q - 1) \le q^{2 d} + q^2 - (q^{d + 1} + q^d)$. -/
theorem ncard_invMulSet_mul_sub_one_le_expanded [Finite F] [FiniteDimensional F E]
    {X : Submodule F E} (hd : 1 ≤ Module.finrank F X) :
    (invMulSet X).ncard * (Nat.card F - 1) ≤
      Nat.card F ^ (2 * Module.finrank F X) + Nat.card F ^ 2 -
        (Nat.card F ^ (Module.finrank F X + 1) + Nat.card F ^ Module.finrank F X) := by
  set q := Nat.card F; set d := Module.finrank F X; have hq : 1 < q := Finite.one_lt_card
  have hqd : q ≤ q ^ d := by simpa using Nat.pow_le_pow_right (by omega) hd
  refine (ncard_invMulSet_mul_sub_one_le hd).trans_eq ?_
  change (q ^ d - 1) * (q ^ d - q) + q * (q - 1) = q ^ (2 * d) + q ^ 2 - (q ^ (d + 1) + q ^ d)
  refine Nat.eq_sub_of_add_eq ?_
  zify [hqd, Nat.one_le_pow d q (by omega), hq.le]
  rw [pow_succ, two_mul d, pow_add]; ring
/-- When $\dim_F X = 1$, $\mathcal{X}^{-1}\mathcal{X} = \mathrm{range}(\mathrm{algebraMap}\,F\,E)$.
-/
theorem invMulSet_eq_range_algebraMap_of_finrank_eq_one {X : Submodule F E}
    (hX : Module.finrank F X = 1) : invMulSet X = Set.range (algebraMap F E) := by
  have hX_ne : X ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hX; omega
  have : Module.Finite F X := Module.finite_of_finrank_pos (by omega)
  refine Set.Subset.antisymm ?_ (range_algebraMap_subset_invMulSet hX_ne)
  obtain ⟨v, hvX, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hX_ne
  have hspan : Submodule.span F {v} = X := Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvX))
    (by rw [finrank_span_singleton hv0, hX])
  intro _ hz; rcases mem_invMulSet_iff.mp hz with ⟨x₁, hx₁, _, x₂, hx₂, rfl⟩
  rw [← hspan, Submodule.mem_span_singleton] at hx₁ hx₂
  rcases hx₁ with ⟨c₁, rfl⟩; rcases hx₂ with ⟨c₂, rfl⟩; refine ⟨c₁⁻¹ * c₂, ?_⟩
  simp only [map_mul, map_inv₀, Algebra.smul_def, mul_inv_rev]
  calc (algebraMap F E c₁)⁻¹ * algebraMap F E c₂
      = (algebraMap F E c₁)⁻¹ * algebraMap F E c₂ * (v⁻¹ * v) := by
          rw [inv_mul_cancel₀ hv0, mul_one]
    _ = v⁻¹ * (algebraMap F E c₁)⁻¹ * (algebraMap F E c₂ * v) := by ring
/-- When $\dim_F X = 1$, $|\mathcal{X}^{-1}\mathcal{X}| = \mathrm{Nat.card}\,F$. -/
theorem ncard_invMulSet_of_finrank_eq_one {X : Submodule F E}
    (hX : Module.finrank F X = 1) : (invMulSet X).ncard = Nat.card F := by
  rw [invMulSet_eq_range_algebraMap_of_finrank_eq_one hX,
    Set.ncard_range_of_injective (algebraMap F E).injective]
/-- For $a \neq 0$, $\dim_F(X \sqcup a X) + t \le 2 \dim_F X \iff t \le \dim_F(X \sqcap a X)$. -/
theorem finrank_sup_scaledSubspace_add_le_iff [FiniteDimensional F E] {X : Submodule F E}
    {a : E} (ha : a ≠ 0) (t : ℕ) :
    Module.finrank F ↥(X ⊔ scaledSubspace F a X) + t ≤ 2 * Module.finrank F X ↔
      t ≤ Module.finrank F ↥(X ⊓ scaledSubspace F a X) := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq X (scaledSubspace F a X)
  rw [finrank_scaledSubspace ha X] at hgrass; omega
/-- For $a \neq 0$ and $t \le 2 \dim_F X$, $\dim_F(X \sqcup a X) \le 2 \dim_F X - t \iff
t \le \dim_F(X \sqcap a X)$. -/
theorem finrank_sup_scaledSubspace_le_sub_iff [FiniteDimensional F E] {X : Submodule F E}
    {a : E} (ha : a ≠ 0) {t : ℕ} (ht : t ≤ 2 * Module.finrank F X) :
    Module.finrank F ↥(X ⊔ scaledSubspace F a X) ≤ 2 * Module.finrank F X - t ↔
      t ≤ Module.finrank F ↥(X ⊓ scaledSubspace F a X) := by
  rw [← finrank_sup_scaledSubspace_add_le_iff ha t]; omega
lemma mem_scaledSubspace_inv_iff {X : Submodule F E} {x a : E} (hx : x ≠ 0) :
    a ∈ scaledSubspace F x⁻¹ X ↔ a * x ∈ X := by
  rw [mem_scaledSubspace_iff_inv_mul (inv_ne_zero hx), inv_inv, mul_comm]
lemma mem_inf_scaledSubspace_inv_iff {X : Submodule F E} {x₁ x₂ a : E} (hx₁ : x₁ ≠ 0)
    (hx₂ : x₂ ≠ 0) :
    a ∈ scaledSubspace F x₁⁻¹ X ⊓ scaledSubspace F x₂⁻¹ X ↔ a * x₁ ∈ X ∧ a * x₂ ∈ X := by
  rw [Submodule.mem_inf, mem_scaledSubspace_inv_iff hx₁, mem_scaledSubspace_inv_iff hx₂]
/-- If $x : \mathrm{Fin}\,t \to E$ is $F$-linearly independent in $X$ and $a \neq 0$ lies in
$\bigcap_{i=1}^t x_i^{-1} X$, then $t \le \dim_F(X \sqcap a X)$. -/
theorem le_finrank_inf_scaledSubspace_of_mem_iInf [FiniteDimensional F E] {X : Submodule F E}
    {t : ℕ} {x : Fin t → E} (hxX : ∀ i, x i ∈ X) (hlin : LinearIndependent F x)
    {a : E} (ha : a ≠ 0) (hmem : a ∈ ⨅ i, scaledSubspace F (x i)⁻¹ X) :
    t ≤ Module.finrank F ↥(X ⊓ scaledSubspace F a X) := by
  have hax : ∀ i, a * x i ∈ X ⊓ scaledSubspace F a X := fun i ↦
    ⟨(mem_scaledSubspace_inv_iff (hlin.ne_zero i)).mp ((Submodule.mem_iInf _).mp hmem i),
      mem_scaledSubspace_iff.mpr ⟨x i, hxX i, rfl⟩⟩
  have hlin_a : LinearIndependent F (fun i ↦ (⟨a * x i, hax i⟩ : ↥(X ⊓ scaledSubspace F a X))) := by
    rw [linearIndependent_iff'] at hlin ⊢; intro s c hc i hi; apply hlin s c _ i hi
    have hcE := congrArg Subtype.val hc
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero,
      ← Algebra.mul_smul_comm, ← Finset.mul_sum] at hcE
    exact (mul_eq_zero.mp hcE).resolve_left ha
  simpa using hlin_a.fintype_card_le_finrank
/-- For $a \neq 0$, $\dim_F(X \sqcap a X) \ge t$ iff there exist $t$ $F$-linearly independent
elements $x_1, \dots, x_t \in X$ with $a \in \bigcap_{i=1}^t x_i^{-1} X$. -/
theorem le_finrank_inf_scaledSubspace_iff_exists [FiniteDimensional F E] {X : Submodule F E}
    {a : E} (ha : a ≠ 0) (t : ℕ) :
    t ≤ Module.finrank F ↥(X ⊓ scaledSubspace F a X) ↔
      ∃ x : Fin t → E, (∀ i, x i ∈ X) ∧ LinearIndependent F x ∧
        a ∈ ⨅ i, scaledSubspace F (x i)⁻¹ X := by
  refine ⟨fun ht ↦ ?_, fun ⟨x, hxX, hlin, hmem⟩ ↦
    le_finrank_inf_scaledSubspace_of_mem_iInf hxX hlin ha hmem⟩
  let b := Module.finBasis F ↥(X ⊓ scaledSubspace F a X)
  let x : Fin t → E := fun i ↦ a⁻¹ * (b (Fin.castLE ht i) : E)
  have hlin : LinearIndependent F x :=
    ((b.linearIndependent.map' _ (Submodule.ker_subtype _)).comp _
      (Fin.castLE_injective ht)).map' (LinearMap.mulLeft F a⁻¹)
      (LinearMap.ker_eq_bot_of_injective (mul_right_injective₀ (inv_ne_zero ha)))
  refine ⟨x, fun i ↦ (mem_scaledSubspace_iff_inv_mul ha).mp (b (Fin.castLE ht i)).2.2, hlin,
    (Submodule.mem_iInf _).mpr fun i ↦ ?_⟩
  rw [mem_scaledSubspace_inv_iff (hlin.ne_zero i), show x i = a⁻¹ * (b (Fin.castLE ht i) : E)
    from rfl, mul_inv_cancel_left₀ ha]; exact (b (Fin.castLE ht i)).2.1
/-- For an intermediate field $L$ of $E / F$, $\mathcal{L}^{-1}\mathcal{L} = L$. -/
theorem invMulSet_toSubmodule (L : IntermediateField F E) :
    invMulSet L.toSubmodule = (L : Set E) := by
  ext z; change z ∈ invMulSet L.toSubmodule ↔ z ∈ L; rw [mem_invMulSet_iff]
  exact ⟨fun ⟨x₁, hx₁, _, x₂, hx₂, h⟩ ↦ h ▸ L.mul_mem (L.inv_mem hx₁) hx₂,
    fun hz ↦ ⟨1, L.one_mem, one_ne_zero, z, hz, by simp⟩⟩
/-- For an intermediate field $L$ of $E / F$, $|\mathcal{L}^{-1}\mathcal{L}| = q^{\dim_F L}$. -/
theorem ncard_invMulSet_toSubmodule [Finite F] [FiniteDimensional F E]
    (L : IntermediateField F E) :
    (invMulSet L.toSubmodule).ncard = Nat.card F ^ Module.finrank F L := by
  rw [invMulSet_toSubmodule]; exact ncard_submodule_coe L.toSubmodule
lemma sup_scaledSubspace_toSubmodule_eq_self {L : IntermediateField F E} {a : E} (ha : a ∈ L) :
    L.toSubmodule ⊔ scaledSubspace F a L.toSubmodule = L.toSubmodule := by
  rw [sup_eq_left]; intro z hz; rcases mem_scaledSubspace_iff.mp hz with ⟨x, hx, rfl⟩
  exact L.mul_mem ha hx
/-- For an intermediate field $L$ and $a \notin L$, $\dim_F(L \sqcup a L) = 2 \dim_F L$. -/
theorem finrank_sup_scaledSubspace_toSubmodule_of_notMem [FiniteDimensional F E]
    {L : IntermediateField F E} {a : E} (ha : a ∉ L) :
    Module.finrank F ↥(L.toSubmodule ⊔ scaledSubspace F a L.toSubmodule) = 2 * Module.finrank F L :=
  (finrank_sup_scaledSubspace_eq_two_mul_iff_notMem_invMulSet
    (fun h : a = 0 ↦ ha (h.symm ▸ L.zero_mem))).mpr (by rwa [invMulSet_toSubmodule])
lemma scaledSubspace_inv_span_pair {u₁ u₂ : E} (hu₁ : u₁ ≠ 0) :
    scaledSubspace F u₁⁻¹ (Submodule.span F {u₁, u₂}) = Submodule.span F {1, u₁⁻¹ * u₂} := by
  rw [scaledSubspace_def, Submodule.map_span]; congr 1; ext x; simp [inv_mul_cancel₀ hu₁, or_comm]
lemma mulSubspace_span_one_pair (u : E) (A : Submodule F E) :
    mulSubspace (Submodule.span F {1, u}) A = A ⊔ scaledSubspace F u A := by
  rw [Set.insert_eq, Submodule.span_union, mulSubspace_sup_left,
    mulSubspace_span_singleton_left, mulSubspace_span_singleton_left, scaledSubspace_one]
/-- For $U = \mathrm{span}_F\{u_1, u_2\}$ ($u_1 \neq 0$),
$\dim_F(U \cdot A) = \dim_F(A \sqcup (u_1^{-1} u_2) A)$. -/
theorem finrank_mulSubspace_span_pair {u₁ u₂ : E} (hu₁ : u₁ ≠ 0) (A : Submodule F E) :
    Module.finrank F (mulSubspace (Submodule.span F {u₁, u₂}) A) =
      Module.finrank F ↥(A ⊔ scaledSubspace F (u₁⁻¹ * u₂) A) := by
  rw [← finrank_scaledSubspace (inv_ne_zero hu₁) (mulSubspace (Submodule.span F {u₁, u₂}) A),
    ← scaledSubspace_mulSubspace_left, scaledSubspace_inv_span_pair hu₁, mulSubspace_span_one_pair]
/-- For $U = \mathrm{span}_F\{u_1, u_2\}$ ($u_1 \neq 0$) and $A \neq \bot$,
$\dim_F(U \cdot A) = 2 \dim_F A \iff u_1^{-1} u_2 \notin \mathcal{A}^{-1}\mathcal{A}$. -/
theorem finrank_mulSubspace_span_pair_eq_two_mul_iff [FiniteDimensional F E] {u₁ u₂ : E}
    (hu₁ : u₁ ≠ 0) {A : Submodule F E} (hA : A ≠ ⊥) :
    Module.finrank F (mulSubspace (Submodule.span F {u₁, u₂}) A) = 2 * Module.finrank F A ↔
      u₁⁻¹ * u₂ ∉ invMulSet A := by
  rw [finrank_mulSubspace_span_pair hu₁ A]
  by_cases hu : u₁⁻¹ * u₂ = 0
  · rw [hu, scaledSubspace_zero, sup_bot_eq]
    obtain ⟨a, haA, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA
    have hpos := one_le_finrank_of_ne_bot hA
    exact ⟨fun h ↦ by omega, fun h ↦ (h (mem_invMulSet_iff.mpr ⟨a, haA, ha0, 0, A.zero_mem,
      by simp⟩)).elim⟩
  · exact finrank_sup_scaledSubspace_eq_two_mul_iff_notMem_invMulSet hu
private lemma ncard_diff_invMulSet_add [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {A : Submodule F E} (hAK : A ≤ K.toSubmodule) :
    ((K : Set E) \ invMulSet A).ncard + (invMulSet A).ncard = Nat.card F ^ Module.finrank F K := by
  have : Finite E := Module.finite_of_finite F
  have hsub : invMulSet A ⊆ (K : Set E) := by
    rw [← invMulSet_toSubmodule K, invMulSet_def, invMulSet_def]
    exact fun _ ⟨x₁, hx₁, hx₁0, x₂, hx₂, h⟩ ↦ ⟨x₁, hAK hx₁, hx₁0, x₂, hAK hx₂, h⟩
  exact (Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite _)).trans
    (ncard_submodule_coe K.toSubmodule)
/-- For $A \le K$ of dimension $s = \dim_F A$, $|K \setminus \mathcal{A}^{-1}\mathcal{A}| \ge
q^k - (\frac{q^s - 1}{q - 1}(q^s - q) + q)$. -/
theorem ncard_diff_invMulSet_ge [Finite F] [FiniteDimensional F E] (K : IntermediateField F E)
    {A : Submodule F E} (hAK : A ≤ K.toSubmodule) :
    Nat.card F ^ Module.finrank F K -
      ((Nat.card F ^ Module.finrank F A - 1) / (Nat.card F - 1) *
        (Nat.card F ^ Module.finrank F A - Nat.card F) + Nat.card F) ≤
      ((K : Set E) \ invMulSet A).ncard := by
  have hpart := ncard_diff_invMulSet_add hAK; have hle := ncard_invMulSet_le A; omega
/-- Rational probability lower bound for optimal 2D deletion expansion: for $A \le K$ with
$s = \dim_F A \ge 1$, $1 - \frac{q^{2s} + q^2 - (q^{s+1} + q^s)}{(q - 1) q^k} \le
\frac{|K \setminus \mathcal{A}^{-1}\mathcal{A}|}{q^k}$. -/
theorem ncard_diff_invMulSet_prob_ge [Finite F] [FiniteDimensional F E]
    {K : IntermediateField F E} {A : Submodule F E} (hAK : A ≤ K.toSubmodule)
    (hA : 1 ≤ Module.finrank F A) :
    1 - ((Nat.card F ^ (2 * Module.finrank F A) + Nat.card F ^ 2 -
          (Nat.card F ^ (Module.finrank F A + 1) + Nat.card F ^ Module.finrank F A) : ℕ) : ℚ) /
        (((Nat.card F - 1 : ℕ) : ℚ) * ((Nat.card F ^ Module.finrank F K : ℕ) : ℚ)) ≤
      (((K : Set E) \ invMulSet A).ncard : ℚ) / ((Nat.card F ^ Module.finrank F K : ℕ) : ℚ) := by
  set q := Nat.card F; set k := Module.finrank F K; have hq : 1 < q := Finite.one_lt_card
  have hq1 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hqk : (0 : ℚ) < ((q ^ k : ℕ) : ℚ) := by exact_mod_cast Nat.pow_pos (by omega : 0 < q)
  have hdiff : (((K : Set E) \ invMulSet A).ncard : ℚ) / ((q ^ k : ℕ) : ℚ) =
      1 - ((invMulSet A).ncard : ℚ) / ((q ^ k : ℕ) : ℚ) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hqk.ne']
    exact_mod_cast ncard_diff_invMulSet_add hAK
  rw [hdiff, sub_le_sub_iff_left, div_le_div_iff₀ hqk (mul_pos hq1 hqk), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ncard_invMulSet_mul_sub_one_le_expanded hA)
    hqk.le
/-- If $y_1^{-1} y_2 = x_1 x_2^{-1} \in \mathcal{X}\mathcal{X}^{-1}$ ($x_2 \neq 0$, $y_1 \neq 0$),
then $(y_1 x_1) R \le y_1 (R \cdot X) \sqcap y_2 (R \cdot X)$. -/
theorem scaledSubspace_le_inf_scaledSubspace_mulSubspace {R X : Submodule F E} {x₁ x₂ y₁ y₂ : E}
    (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X) (hx₂0 : x₂ ≠ 0) (hy₁0 : y₁ ≠ 0) (hy : y₁⁻¹ * y₂ = x₁ * x₂⁻¹) :
    scaledSubspace F (y₁ * x₁) R ≤
      scaledSubspace F y₁ (mulSubspace R X) ⊓ scaledSubspace F y₂ (mulSubspace R X) := by
  refine le_inf (by rw [scaledSubspace_mul]; exact
    scaledSubspace_mono y₁ (scaledSubspace_le_mulSubspace_right hx₁)) ?_
  have hyx : y₁ * x₁ = y₂ * x₂ := calc
    y₁ * x₁ = y₁ * (x₁ * x₂⁻¹ * x₂) := by rw [mul_assoc, inv_mul_cancel₀ hx₂0, mul_one]
    _ = y₂ * x₂ := by rw [← hy, ← mul_assoc, mul_inv_cancel_left₀ hy₁0]
  rw [hyx, scaledSubspace_mul]
  exact scaledSubspace_mono y₂ (scaledSubspace_le_mulSubspace_right hx₂)
end InvMulSet

end Papers.arxiv_2607_16890
