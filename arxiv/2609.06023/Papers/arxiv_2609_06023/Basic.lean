module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Ingrosso,
   "A Note on Additive Diameter", arXiv:2609.06023 (v1), https://arxiv.org/abs/2609.06023v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Algebra.Lie.SpecialLinear.Parabolic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Additive Diameters of Group and Lie Algebra Representations

This module formalizes Section 2.1 and the algebraic definitions of Section 2.2 of Ernesto
Ingrosso, "A Note on Additive Diameter" (`arXiv:2609.06023v1`), defining group-additive
diameters, conjugation actions of $\mathrm{GL}_n(\mathbb{C})$ and $\mathrm{SL}_n(\mathbb{C})$ on
$\mathfrak{sl}_n(\mathbb{C})$, and elementary and monomial Lie-additive diameters.

## Main declarations

* `groupTranslate`, `orbitSpan`, `orbitSpan_minimal`, `groupAddDiam`, `groupAddDiam_def`,
  `groupAddDiam_ne_top_iff_orbitSpan_eq_top`, `groupAddDiam_pos`, `groupAddDiam_mono`,
  `ceil_finrank_div_le_groupAddDiam`, `IsOptimalGroupAddDiam`: group-additive diameter
  $\mathrm{diam}^G_+(V, U)$, orbit-generation characterization of finiteness, and the
  lower bound $\lceil \dim V / \dim U \rceil$.
* `glConjRep`, `slConjRep`, `glConjSubspace`, `slConjSubspace`, `glConjAddDiam`,
  `slConjAddDiam`, `sl_conj_orbit_eq_gl_conj_orbit`, `glConjAddDiam_eq_slConjAddDiam`:
  conjugation actions $A^g = g^{-1} A g$ of $\mathrm{GL}_n(\mathbb{C})$ and
  $\mathrm{SL}_n(\mathbb{C})$ on $\mathfrak{sl}_n(\mathbb{C})$, equality of their orbits, and
  equality of their additive diameters.
* `lieAddDiam`, `lieAddDiam_def`, `IsLieMonomialOp`, `monomialLieAddDiam`,
  `monomialLieAddDiam_def`, `monomialLieAddDiam_le_lieAddDiam`, `finrank_map_lie_le`,
  `exists_finrank_map_lie_lt`, `exists_monomialLieAddDiam_lt_lieAddDiam`: elementary Lie-additive
  diameter $\mathrm{diam}^{\mathfrak{g}}_+(V, U)$, monomial Lie-additive diameter
  $\mathrm{diam}^{\mathfrak{g},\mathrm{mon}}_+(V, U)$, the inequality
  $\mathrm{diam}^{\mathfrak{g},\mathrm{mon}}_+(V, U) \le
  \mathrm{diam}^{\mathfrak{g}}_+(V, U)$, and strict-separation witnesses.

## Source correspondence

* Section 2.1: `groupTranslate`, `orbitSpan`, `orbitSpan_minimal`, `groupAddDiam`,
  `groupAddDiam_ne_top_iff_orbitSpan_eq_top`, `ceil_finrank_div_le_groupAddDiam`,
  `IsOptimalGroupAddDiam`, `glConjRep`, `slConjRep`, `sl_conj_orbit_eq_gl_conj_orbit`,
  `glConjAddDiam_eq_slConjAddDiam`.
* Section 2.2: `lieAddDiam`, `IsLieMonomialOp`, `monomialLieAddDiam`,
  `monomialLieAddDiam_le_lieAddDiam`, `finrank_map_lie_le`, `exists_finrank_map_lie_lt`,
  `exists_monomialLieAddDiam_lt_lieAddDiam`.
-/

@[expose] public section

namespace Papers.arxiv_2609_06023

open LieAlgebra.SpecialLinear Matrix

section GroupDiameter

variable {K : Type*} [Field K] {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- The translate `U^g = ρ(g)(U)` of a subspace `U ≤ V` under `g : G`. -/
def groupTranslate (ρ : Representation K G V) (U : Submodule K V) (g : G) : Submodule K V :=
  U.map (ρ g)

/-- Definitional unfolding of `groupTranslate`. -/
theorem groupTranslate_def (ρ : Representation K G V) (U : Submodule K V) (g : G) :
    groupTranslate ρ U g = U.map (ρ g) :=
  rfl

@[simp]
theorem groupTranslate_one (ρ : Representation K G V) (U : Submodule K V) :
    groupTranslate ρ U 1 = U := by
  ext x
  simp [groupTranslate]

theorem groupTranslate_mul (ρ : Representation K G V) (U : Submodule K V) (g h : G) :
    groupTranslate ρ U (g * h) = groupTranslate ρ (groupTranslate ρ U h) g := by
  ext x
  simp only [groupTranslate, Submodule.mem_map, map_mul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨ρ h y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, rfl⟩

theorem groupTranslate_mono (ρ : Representation K G V) {U₁ U₂ : Submodule K V}
    (hU : U₁ ≤ U₂) (g : G) :
    groupTranslate ρ U₁ g ≤ groupTranslate ρ U₂ g :=
  Submodule.map_mono hU

private noncomputable def repLinearEquiv (ρ : Representation K G V) (g : G) : V ≃ₗ[K] V where
  toLinearMap := ρ g
  invFun := ρ g⁻¹
  left_inv v := by
    have h : (ρ g⁻¹ * ρ g) v = v := by
      rw [← map_mul, inv_mul_cancel, map_one]
      rfl
    exact h
  right_inv v := by
    have h : (ρ g * ρ g⁻¹) v = v := by
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    exact h

theorem groupTranslate_eq_top_iff (ρ : Representation K G V) (U : Submodule K V) (g : G) :
    groupTranslate ρ U g = ⊤ ↔ U = ⊤ := by
  let e : V ≃ₗ[K] V := repLinearEquiv ρ g
  constructor
  · intro h
    ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : e x ∈ groupTranslate ρ U g := h ▸ Submodule.mem_top
    rcases hx with ⟨y, hy, hyx⟩
    have hy' : y = x := e.injective hyx
    exact hy' ▸ hy
  · rintro rfl
    ext x
    simp only [Submodule.mem_top, iff_true]
    exact ⟨e.symm x, Submodule.mem_top, e.apply_symm_apply x⟩

theorem finrank_groupTranslate (ρ : Representation K G V) (U : Submodule K V) (g : G) :
    Module.finrank K (groupTranslate ρ U g) = Module.finrank K U :=
  ((repLinearEquiv ρ g).submoduleMap U).finrank_eq.symm

/-- The subspace `⟨U^G⟩ = ∑_{g ∈ G} U^g` generated by the `G`-orbit of `U`. -/
def orbitSpan (ρ : Representation K G V) (U : Submodule K V) : Submodule K V :=
  ⨆ g : G, groupTranslate ρ U g

/-- Definitional unfolding of `orbitSpan`. -/
theorem orbitSpan_def (ρ : Representation K G V) (U : Submodule K V) :
    orbitSpan ρ U = ⨆ g : G, groupTranslate ρ U g :=
  rfl

theorem groupTranslate_le_orbitSpan (ρ : Representation K G V) (U : Submodule K V) (g : G) :
    groupTranslate ρ U g ≤ orbitSpan ρ U :=
  le_iSup (groupTranslate ρ U) g

theorem le_orbitSpan (ρ : Representation K G V) (U : Submodule K V) :
    U ≤ orbitSpan ρ U := by
  simpa using groupTranslate_le_orbitSpan ρ U 1

theorem groupTranslate_orbitSpan (ρ : Representation K G V) (U : Submodule K V) (g : G) :
    groupTranslate ρ (orbitSpan ρ U) g = orbitSpan ρ U := by
  let e : V ≃ₗ[K] V := repLinearEquiv ρ g
  apply le_antisymm
  · rw [groupTranslate, orbitSpan, Submodule.map_iSup]
    refine iSup_le fun h ↦ ?_
    rw [← groupTranslate_def, ← groupTranslate_mul]
    exact groupTranslate_le_orbitSpan ρ U (g * h)
  · intro x hx
    have hsub : groupTranslate ρ (orbitSpan ρ U) g⁻¹ ≤ orbitSpan ρ U := by
      rw [groupTranslate, orbitSpan, Submodule.map_iSup]
      refine iSup_le fun h ↦ ?_
      rw [← groupTranslate_def, ← groupTranslate_mul]
      exact groupTranslate_le_orbitSpan ρ U (g⁻¹ * h)
    have hx' : e.symm x ∈ orbitSpan ρ U := hsub (Submodule.mem_map_of_mem hx)
    exact ⟨e.symm x, hx', e.apply_symm_apply x⟩

/-- `orbitSpan ρ U` is the smallest `G`-invariant subspace of `V` containing `U`. -/
theorem orbitSpan_minimal (ρ : Representation K G V) {U W : Submodule K V}
    (hUW : U ≤ W) (hW : ∀ g : G, groupTranslate ρ W g ≤ W) :
    orbitSpan ρ U ≤ W :=
  iSup_le fun g ↦ (groupTranslate_mono ρ hUW g).trans (hW g)

/-- The `G`-additive diameter `diam^G_+(V, U)` in `ℕ∞`, equal to the least `m ≥ 1` such that
`V = U^{g_1} + ⋯ + U^{g_m}` for some `g_1, ..., g_m ∈ G`, or `⊤` if no such `m` exists. -/
noncomputable def groupAddDiam (ρ : Representation K G V) (U : Submodule K V) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ m = k ∧
    ∃ g : Fin k → G, (⨆ i : Fin k, groupTranslate ρ U (g i)) = ⊤ }

/-- Definitional unfolding of `groupAddDiam`. -/
theorem groupAddDiam_def (ρ : Representation K G V) (U : Submodule K V) :
    groupAddDiam ρ U = sInf { m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ m = k ∧
      ∃ g : Fin k → G, (⨆ i : Fin k, groupTranslate ρ U (g i)) = ⊤ } :=
  rfl

theorem groupAddDiam_le_of_iSup_eq_top {ρ : Representation K G V} {U : Submodule K V}
    {k : ℕ} (hk : 1 ≤ k) {g : Fin k → G}
    (hspan : (⨆ i : Fin k, groupTranslate ρ U (g i)) = ⊤) :
    groupAddDiam ρ U ≤ k :=
  sInf_le ⟨k, hk, rfl, g, hspan⟩

theorem exists_of_groupAddDiam_le_nat {ρ : Representation K G V} {U : Submodule K V}
    {m : ℕ} (hm : groupAddDiam ρ U ≤ m) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ ∃ g : Fin k → G, (⨆ i : Fin k, groupTranslate ρ U (g i)) = ⊤ := by
  classical
  have hex : ∃ k : ℕ, 1 ≤ k ∧ ∃ g : Fin k → G, (⨆ i : Fin k, groupTranslate ρ U (g i)) = ⊤ := by
    by_contra hall
    push Not at hall
    have hemp :
        { x : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ x = k ∧
          ∃ g : Fin k → G, (⨆ i : Fin k, groupTranslate ρ U (g i)) = ⊤ } = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro k hk1 _ g hspan
      exact hall k hk1 g hspan
    have htop : groupAddDiam ρ U = ⊤ := by
      rw [groupAddDiam, hemp, sInf_empty]
    rw [htop] at hm
    exact (ENat.natCast_ne_top m) (top_le_iff.mp hm)
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk1, g, hspan⟩ := Nat.find_spec hex
  have hk₀_le : (k₀ : ℕ∞) ≤ groupAddDiam ρ U := by
    refine le_sInf ?_
    rintro x ⟨k, hk1', rfl, g', hspan'⟩
    exact Nat.cast_le.mpr (Nat.find_min' hex ⟨hk1', g', hspan'⟩)
  have hkm : k₀ ≤ m := Nat.cast_le.mp (hk₀_le.trans hm)
  exact ⟨k₀, hk1, hkm, g, hspan⟩

theorem groupAddDiam_pos (ρ : Representation K G V) (U : Submodule K V) :
    1 ≤ groupAddDiam ρ U := by
  refine le_sInf ?_
  rintro x ⟨k, hk1, rfl, _⟩
  exact Nat.cast_le.mpr hk1

theorem groupAddDiam_mono (ρ : Representation K G V) {U₁ U₂ : Submodule K V}
    (hU : U₁ ≤ U₂) :
    groupAddDiam ρ U₂ ≤ groupAddDiam ρ U₁ := by
  refine sInf_le_sInf ?_
  rintro x ⟨k, hk1, rfl, g, hspan⟩
  refine ⟨k, hk1, rfl, g, top_le_iff.mp ?_⟩
  rw [← hspan]
  exact iSup_mono fun i ↦ groupTranslate_mono ρ hU (g i)

theorem finrank_iSup_fin_le [FiniteDimensional K V] :
    ∀ (k : ℕ) (W : Fin k → Submodule K V),
      Module.finrank K (⨆ i : Fin k, W i : Submodule K V) ≤ ∑ i : Fin k, Module.finrank K (W i)
  | 0, _ => by simp
  | k + 1, W => by
    have hsplit : (⨆ i : Fin (k + 1), W i) = W 0 ⊔ ⨆ i : Fin k, W i.succ := by
      apply le_antisymm
      · refine iSup_le fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup (fun j : Fin k ↦ W j.succ) j)
      · exact sup_le (le_iSup (α := Submodule K V) W 0)
          (iSup_le fun j ↦ le_iSup (α := Submodule K V) W j.succ)
    rw [hsplit, Fin.sum_univ_succ]
    have hsup_le :
        Module.finrank K (W 0 ⊔ ⨆ i : Fin k, W i.succ : Submodule K V) ≤
          Module.finrank K (W 0) + Module.finrank K (⨆ i : Fin k, W i.succ : Submodule K V) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq (W 0) (⨆ i : Fin k, W i.succ)
      omega
    exact le_trans hsup_le
      (Nat.add_le_add_left (finrank_iSup_fin_le k (fun j ↦ W j.succ)) _)

/-- For finite-dimensional `V`, `diam^G_+(V, U)` is finite if and only if `⟨U^G⟩ = V`. -/
theorem groupAddDiam_ne_top_iff_orbitSpan_eq_top [FiniteDimensional K V]
    (ρ : Representation K G V) (U : Submodule K V) :
    groupAddDiam ρ U ≠ ⊤ ↔ orbitSpan ρ U = ⊤ := by
  classical
  constructor
  · intro hne
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
    have hm_le : groupAddDiam ρ U ≤ m := hm ▸ le_rfl
    obtain ⟨k, _, _, g, hspan⟩ := exists_of_groupAddDiam_le_nat hm_le
    refine top_le_iff.mp ?_
    rw [← hspan]
    exact iSup_le fun i ↦ groupTranslate_le_orbitSpan ρ U (g i)
  · intro horb
    have hvec : ∀ v : V, ∃ F : Finset G, v ∈ ⨆ g ∈ F, groupTranslate ρ U g := by
      intro v
      have hv : v ∈ Submodule.span K (⋃ g : G, (groupTranslate ρ U g : Set V)) := by
        rw [← Submodule.iSup_eq_span, ← orbitSpan_def, horb]
        trivial
      obtain ⟨f, s, hs_sub, hv_span⟩ := Submodule.mem_span_iff_exists_finset_subset.mp hv
      have hex_g : ∀ x ∈ s, ∃ g : G, x ∈ groupTranslate ρ U g := by
        intro x hx
        simpa using hs_sub hx
      choose g_of hg_of using hex_g
      let F : Finset G := s.attach.image fun x ↦ g_of x.1 x.2
      refine ⟨F, ?_⟩
      rw [← hv_span.2]
      refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ (f x) ?_
      have hgF : g_of x hx ∈ F := Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      exact Submodule.mem_iSup_of_mem (g_of x hx) (Submodule.mem_iSup_of_mem hgF (hg_of x hx))
    let b := Module.finBasis K V
    choose F_of hF_of using fun i ↦ hvec (b i)
    let F : Finset G := Finset.univ.biUnion F_of
    have hFeq : (⨆ g ∈ F, groupTranslate ρ U g) = ⊤ := by
      apply top_le_iff.mp
      rw [← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hsub : (⨆ g ∈ F_of i, groupTranslate ρ U g) ≤ ⨆ g ∈ F, groupTranslate ρ U g := by
        refine iSup₂_le fun g hg ↦ ?_
        have hgF : g ∈ F := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hg⟩
        exact le_iSup₂ (f := fun g (_ : g ∈ F) ↦ groupTranslate ρ U g) g hgF
      exact hsub (hF_of i)
    by_cases hFne : F.Nonempty
    · let e : Fin F.card ≃ F := F.equivFin.symm
      have hspan : (⨆ i : Fin F.card, groupTranslate ρ U (e i).1) = ⊤ := by
        rw [← hFeq]
        apply le_antisymm
        · exact iSup_le fun i ↦ le_iSup₂ (f := fun g (_ : g ∈ F) ↦ groupTranslate ρ U g)
            (e i).1 (e i).2
        · refine iSup₂_le fun g hg ↦ ?_
          let i : Fin F.card := e.symm ⟨g, hg⟩
          have hi : (e i).1 = g := congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)
          exact hi ▸ le_iSup (fun j : Fin F.card ↦ groupTranslate ρ U (e j).1) i
      have hk1 : 1 ≤ F.card := Finset.card_pos.mpr hFne
      have hle : groupAddDiam ρ U ≤ F.card := groupAddDiam_le_of_iSup_eq_top hk1 hspan
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      rw [hFne] at hFeq
      simp only [Finset.notMem_empty, iSup_of_empty, iSup_bot] at hFeq
      have hUbot : U = ⊥ := eq_bot_iff.mpr (le_top.trans hFeq.symm.le)
      have hspan : (⨆ _ : Fin 1, groupTranslate ρ U (1 : G)) = ⊤ := by
        simp [hFeq.symm, hUbot]
      have hle : groupAddDiam ρ U ≤ (1 : ℕ) := groupAddDiam_le_of_iSup_eq_top le_rfl hspan
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle

/-- If `U ≠ 0` and `diam^G_+(V, U) = m < ∞`, then `⌈dim V / dim U⌉ ≤ m`. -/
theorem ceil_finrank_div_le_groupAddDiam [FiniteDimensional K V]
    (ρ : Representation K G V) {U : Submodule K V} (hU : U ≠ ⊥)
    {m : ℕ} (hm : groupAddDiam ρ U ≤ m) :
    ⌈(Module.finrank K V : ℝ) / (Module.finrank K U : ℝ)⌉₊ ≤ m := by
  obtain ⟨k, _, hkm, g, hspan⟩ := exists_of_groupAddDiam_le_nat hm
  have hUpos : 0 < Module.finrank K U := by
    rw [pos_iff_ne_zero]
    intro h0
    exact hU ((Submodule.finrank_eq_zero).mp h0)
  have hUreal : (0 : ℝ) < (Module.finrank K U : ℝ) := Nat.cast_pos.mpr hUpos
  have hdim_le : Module.finrank K V ≤ k * Module.finrank K U := by
    calc
      Module.finrank K V = Module.finrank K (⊤ : Submodule K V) := (_root_.finrank_top K V).symm
      _ = Module.finrank K (⨆ i : Fin k, groupTranslate ρ U (g i) : Submodule K V) := by
        rw [hspan]
      _ ≤ ∑ i : Fin k, Module.finrank K (groupTranslate ρ U (g i)) :=
        finrank_iSup_fin_le k (fun i ↦ groupTranslate ρ U (g i))
      _ = ∑ _i : Fin k, Module.finrank K U := by
        simp_rw [finrank_groupTranslate]
      _ = k * Module.finrank K U := by simp
  have hdiv : (Module.finrank K V : ℝ) / (Module.finrank K U : ℝ) ≤ (k : ℝ) := by
    rw [div_le_iff₀ hUreal]
    exact_mod_cast hdim_le
  exact le_trans (Nat.ceil_le.mpr hdiv) hkm

/-- A finite `G`-additive diameter is called *optimal* when it equals `⌈dim V / dim U⌉`. -/
def IsOptimalGroupAddDiam (ρ : Representation K G V) (U : Submodule K V) : Prop :=
  ∃ m : ℕ, groupAddDiam ρ U = m ∧
    m = ⌈(Module.finrank K V : ℝ) / (Module.finrank K U : ℝ)⌉₊

/-- Unfolding characterization of `IsOptimalGroupAddDiam`. -/
theorem isOptimalGroupAddDiam_iff (ρ : Representation K G V) (U : Submodule K V) :
    IsOptimalGroupAddDiam ρ U ↔
      ∃ m : ℕ, groupAddDiam ρ U = m ∧
        m = ⌈(Module.finrank K V : ℝ) / (Module.finrank K U : ℝ)⌉₊ :=
  Iff.rfl

end GroupDiameter

section ConjugationSL

/-- Conjugation action `A^g = g⁻¹ A g` of `GL_n(ℂ)` on `sl_n(ℂ)`, realized as a representation
of `(GL (Fin n) ℂ)ᵐᵒᵖ` on `sl (Fin n) ℂ`. -/
noncomputable def glConjRep (n : ℕ) :
    Representation ℂ (Matrix.GeneralLinearGroup (Fin n) ℂ)ᵐᵒᵖ (sl (Fin n) ℂ) where
  toFun g :=
    { toFun := fun A ↦
        ⟨(g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.1 * (g.unop : Matrix (Fin n) (Fin n) ℂ),
          LinearMap.mem_ker.mpr <| by
            have hmul : (g.unop : Matrix (Fin n) (Fin n) ℂ) *
                (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
              simp
            rw [Matrix.traceLinearMap_apply, Matrix.trace_mul_cycle, hmul, Matrix.one_mul]
            exact LinearMap.mem_ker.mp A.2⟩
      map_add' := fun A B ↦ Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ Subtype.ext <| by simp }
  map_one' := LinearMap.ext fun A ↦ Subtype.ext <| by simp
  map_mul' := fun g h ↦ LinearMap.ext fun A ↦ Subtype.ext <| by
    have hinv : ((g * h).unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
        (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
      apply Matrix.inv_eq_right_inv
      have hgmul :
          (g.unop : Matrix (Fin n) (Fin n) ℂ) * (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simp
      have hhmul :
          (h.unop : Matrix (Fin n) (Fin n) ℂ) * (h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simp
      have hgh : ((g * h).unop : Matrix (Fin n) (Fin n) ℂ) =
          (h.unop : Matrix (Fin n) (Fin n) ℂ) * (g.unop : Matrix (Fin n) (Fin n) ℂ) := by
        simp [MulOpposite.unop_mul]
      calc
        ((g * h).unop : Matrix (Fin n) (Fin n) ℂ) *
            ((g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ))
            = (h.unop : Matrix (Fin n) (Fin n) ℂ) *
                ((g.unop : Matrix (Fin n) (Fin n) ℂ) * (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ)) *
                (h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
              rw [hgh]
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hgmul, Matrix.mul_one, hhmul]
    change ((g * h).unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.1 *
        ((g * h).unop : Matrix (Fin n) (Fin n) ℂ) =
      (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
        ((h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.1 * (h.unop : Matrix (Fin n) (Fin n) ℂ)) *
        (g.unop : Matrix (Fin n) (Fin n) ℂ)
    rw [hinv]
    simp [MulOpposite.unop_mul, Matrix.mul_assoc]

/-- Conjugation action `A^g = g⁻¹ A g` of `SL_n(ℂ)` on `sl_n(ℂ)`, realized as a representation
of `(SL (Fin n) ℂ)ᵐᵒᵖ` on `sl (Fin n) ℂ`. -/
noncomputable def slConjRep (n : ℕ) :
    Representation ℂ (Matrix.SpecialLinearGroup (Fin n) ℂ)ᵐᵒᵖ (sl (Fin n) ℂ) where
  toFun g :=
    { toFun := fun A ↦
        ⟨(g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.1 * (g.unop : Matrix (Fin n) (Fin n) ℂ),
          LinearMap.mem_ker.mpr <| by
            have hmul : (g.unop : Matrix (Fin n) (Fin n) ℂ) *
                (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
              simp
            rw [Matrix.traceLinearMap_apply, Matrix.trace_mul_cycle, hmul, Matrix.one_mul]
            exact LinearMap.mem_ker.mp A.2⟩
      map_add' := fun A B ↦ Subtype.ext <| by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c A ↦ Subtype.ext <| by simp }
  map_one' := LinearMap.ext fun A ↦ Subtype.ext <| by simp
  map_mul' := fun g h ↦ LinearMap.ext fun A ↦ Subtype.ext <| by
    have hinv : ((g * h).unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
        (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
      apply Matrix.inv_eq_right_inv
      have hgmul :
          (g.unop : Matrix (Fin n) (Fin n) ℂ) * (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simp
      have hhmul :
          (h.unop : Matrix (Fin n) (Fin n) ℂ) * (h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simp
      have hgh : ((g * h).unop : Matrix (Fin n) (Fin n) ℂ) =
          (h.unop : Matrix (Fin n) (Fin n) ℂ) * (g.unop : Matrix (Fin n) (Fin n) ℂ) := by
        simp [MulOpposite.unop_mul]
      calc
        ((g * h).unop : Matrix (Fin n) (Fin n) ℂ) *
            ((g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * (h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ))
            = (h.unop : Matrix (Fin n) (Fin n) ℂ) *
                ((g.unop : Matrix (Fin n) (Fin n) ℂ) * (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ)) *
                (h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
              rw [hgh]
              simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hgmul, Matrix.mul_one, hhmul]
    change ((g * h).unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.1 *
        ((g * h).unop : Matrix (Fin n) (Fin n) ℂ) =
      (g.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) *
        ((h.unop⁻¹ : Matrix (Fin n) (Fin n) ℂ) * A.1 * (h.unop : Matrix (Fin n) (Fin n) ℂ)) *
        (g.unop : Matrix (Fin n) (Fin n) ℂ)
    rw [hinv]
    simp [MulOpposite.unop_mul, Matrix.mul_assoc]

/-- Conjugation translate `U^g = g⁻¹ U g` of `U ≤ sl_n(ℂ)` by `g : SL (Fin n) ℂ`. -/
noncomputable def slConjSubspace {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ))
    (g : Matrix.SpecialLinearGroup (Fin n) ℂ) : Submodule ℂ (sl (Fin n) ℂ) :=
  groupTranslate (slConjRep n) U (MulOpposite.op g)

/-- Definitional unfolding of `slConjSubspace`. -/
theorem slConjSubspace_def {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ))
    (g : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    slConjSubspace U g = groupTranslate (slConjRep n) U (MulOpposite.op g) :=
  rfl

/-- Conjugation translate `U^g = g⁻¹ U g` of `U ≤ sl_n(ℂ)` by `g : GL (Fin n) ℂ`. -/
noncomputable def glConjSubspace {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ))
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) : Submodule ℂ (sl (Fin n) ℂ) :=
  groupTranslate (glConjRep n) U (MulOpposite.op g)

@[simp]
theorem slConjSubspace_one {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) :
    slConjSubspace U 1 = U :=
  groupTranslate_one (slConjRep n) U

theorem slConjSubspace_mul {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ))
    (g h : Matrix.SpecialLinearGroup (Fin n) ℂ) :
    slConjSubspace U (g * h) = slConjSubspace (slConjSubspace U g) h := by
  simpa [slConjSubspace, MulOpposite.op_mul] using
    groupTranslate_mul (slConjRep n) U (MulOpposite.op h) (MulOpposite.op g)

/-- The `SL_n(ℂ)`-additive diameter of `sl_n(ℂ)` with respect to `U` under conjugation. -/
noncomputable def slConjAddDiam {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) : ℕ∞ :=
  groupAddDiam (slConjRep n) U

/-- The `GL_n(ℂ)`-additive diameter of `sl_n(ℂ)` with respect to `U` under conjugation. -/
noncomputable def glConjAddDiam {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) : ℕ∞ :=
  groupAddDiam (glConjRep n) U

/-- Direct characterization of `slConjAddDiam` over tuples `Fin k → SL_n(ℂ)`. -/
theorem slConjAddDiam_eq_sInf {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) :
    slConjAddDiam U = sInf { m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ m = k ∧
      ∃ g : Fin k → Matrix.SpecialLinearGroup (Fin n) ℂ,
        (⨆ i : Fin k, slConjSubspace U (g i)) = ⊤ } := by
  rw [slConjAddDiam, groupAddDiam_def]
  congr 1
  ext m
  constructor
  · rintro ⟨k, hk1, rfl, g, hspan⟩
    refine ⟨k, hk1, rfl, fun i ↦ (g i).unop, ?_⟩
    simpa [slConjSubspace] using hspan
  · rintro ⟨k, hk1, rfl, g, hspan⟩
    exact ⟨k, hk1, rfl, fun i ↦ MulOpposite.op (g i), hspan⟩

/-- Upper-bound introduction rule for `slConjAddDiam` directly from `SL_n(ℂ)` elements. -/
theorem slConjAddDiam_le_of_iSup_eq_top {n k : ℕ} {U : Submodule ℂ (sl (Fin n) ℂ)}
    (hk : 1 ≤ k) {g : Fin k → Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hspan : (⨆ i : Fin k, slConjSubspace U (g i)) = ⊤) :
    slConjAddDiam U ≤ k :=
  groupAddDiam_le_of_iSup_eq_top (ρ := slConjRep n) hk (g := fun i ↦ MulOpposite.op (g i)) hspan

/-- For every `g : GL (Fin n) ℂ`, there exists `g' : SL (Fin n) ℂ` giving the same conjugation
action on `sl (Fin n) ℂ` (by rescaling `g` by an `n`-th root of `(det g)⁻¹`). -/
theorem exists_sl_conj_eq_gl_conj {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∃ g' : Matrix.SpecialLinearGroup (Fin n) ℂ,
      ∀ A : sl (Fin n) ℂ, slConjRep n (MulOpposite.op g') A = glConjRep n (MulOpposite.op g) A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨(g : Matrix (Fin 0) (Fin 0) ℂ), by simp⟩, fun A ↦ Subtype.ext ?_⟩
    ext i
    exact Fin.elim0 i
  · have hdet_ne : ((g : Matrix (Fin n) (Fin n) ℂ).det) ≠ 0 :=
      (Matrix.GeneralLinearGroup.det g).ne_zero
    obtain ⟨lam, hlam⟩ := IsAlgClosed.exists_pow_nat_eq ((g : Matrix (Fin n) (Fin n) ℂ).det)⁻¹ hn
    have hlam_ne : lam ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn.ne'] at hlam
      exact inv_ne_zero hdet_ne hlam.symm
    let M : Matrix (Fin n) (Fin n) ℂ := lam • (g : Matrix (Fin n) (Fin n) ℂ)
    have hMdet : M.det = 1 := by
      simp only [M, Matrix.det_smul, Fintype.card_fin, hlam]
      exact inv_mul_cancel₀ hdet_ne
    let g' : Matrix.SpecialLinearGroup (Fin n) ℂ := ⟨M, hMdet⟩
    refine ⟨g', fun A ↦ Subtype.ext ?_⟩
    have hinv : (g'⁻¹ : Matrix (Fin n) (Fin n) ℂ) =
        lam⁻¹ • (g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
      apply Matrix.inv_eq_right_inv
      have hg' : (g' : Matrix (Fin n) (Fin n) ℂ) = lam • (g : Matrix (Fin n) (Fin n) ℂ) := rfl
      have hgmul : (g : Matrix (Fin n) (Fin n) ℂ) * (g⁻¹ : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        simp
      rw [hg', Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hlam_ne, one_smul,
        hgmul]
    simp only [slConjRep, glConjRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, MulOpposite.unop_op]
    have hg' : (g' : Matrix (Fin n) (Fin n) ℂ) = lam • (g : Matrix (Fin n) (Fin n) ℂ) := rfl
    rw [hinv, hg', Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_inv_cancel₀ hlam_ne, one_smul]

/-- For the conjugation action on `sl_n(ℂ)`, `SL_n(ℂ)` and `GL_n(ℂ)` have identical element
orbits. -/
theorem sl_conj_orbit_eq_gl_conj_orbit {n : ℕ} (A : sl (Fin n) ℂ) :
    Set.range (fun g : Matrix.SpecialLinearGroup (Fin n) ℂ ↦ slConjRep n (MulOpposite.op g) A) =
      Set.range (fun g : Matrix.GeneralLinearGroup (Fin n) ℂ ↦
        glConjRep n (MulOpposite.op g) A) := by
  ext B
  simp only [Set.mem_range]
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨Matrix.SpecialLinearGroup.toGL g, ?_⟩
    ext i j
    simp [slConjRep, glConjRep]
  · rintro ⟨g, rfl⟩
    obtain ⟨g', hg'⟩ := exists_sl_conj_eq_gl_conj g
    exact ⟨g', hg' A⟩

/-- For the conjugation action on `sl_n(ℂ)`, `GL_n(ℂ)` and `SL_n(ℂ)` have identical
additive diameters. -/
theorem glConjAddDiam_eq_slConjAddDiam {n : ℕ} (U : Submodule ℂ (sl (Fin n) ℂ)) :
    glConjAddDiam U = slConjAddDiam U := by
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro x ⟨k, hk1, rfl, g, hspan⟩
    refine ⟨k, hk1, rfl, fun i ↦ MulOpposite.op (Matrix.SpecialLinearGroup.toGL (g i).unop), ?_⟩
    have heq :
        (⨆ i : Fin k, groupTranslate (glConjRep n) U
          (MulOpposite.op (Matrix.SpecialLinearGroup.toGL (g i).unop))) =
        ⨆ i : Fin k, groupTranslate (slConjRep n) U (g i) := by
      refine iSup_congr fun i ↦ ?_
      ext A
      simp [groupTranslate, slConjRep, glConjRep]
    rwa [heq]
  · refine sInf_le_sInf ?_
    rintro x ⟨k, hk1, rfl, g, hspan⟩
    choose g' hg' using fun i : Fin k ↦ exists_sl_conj_eq_gl_conj (g i).unop
    refine ⟨k, hk1, rfl, fun i ↦ MulOpposite.op (g' i), ?_⟩
    have heq :
        (⨆ i : Fin k, groupTranslate (slConjRep n) U (MulOpposite.op (g' i))) =
        ⨆ i : Fin k, groupTranslate (glConjRep n) U (g i) := by
      refine iSup_congr fun i ↦ ?_
      ext A
      have hg'_op : ∀ a : sl (Fin n) ℂ,
          slConjRep n (MulOpposite.op (g' i)) a = glConjRep n (g i) a := by
        intro a
        have h := hg' i a
        rwa [MulOpposite.op_unop] at h
      simp only [groupTranslate, Submodule.mem_map]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, (hg'_op a).symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨a, ha, hg'_op a⟩
    rwa [heq]

end ConjugationSL

section LieDiameter

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra K 𝔤]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- Applying a Lie algebra endomorphism cannot increase subspace dimension:
`dim (dρ(x)(U)) ≤ dim U`. -/
theorem finrank_map_lie_le [FiniteDimensional K V]
    (dρ : 𝔤 →ₗ⁅K⁆ Module.End K V) (U : Submodule K V) (x : 𝔤) :
    Module.finrank K (U.map (dρ x)) ≤ Module.finrank K U :=
  U.finrank_map_le (dρ x)

/-- The elementary Lie-additive diameter `diam^{𝔤}_+(V, U)` in `ℕ∞`, equal to the least `d + 1`
such that `V = U + dρ(x_1)(U) + ⋯ + dρ(x_d)(U)` for some `x_1, ..., x_d ∈ 𝔤`, or `⊤` if no
such decomposition exists. -/
noncomputable def lieAddDiam (dρ : 𝔤 →ₗ⁅K⁆ Module.End K V) (U : Submodule K V) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ d : ℕ, m = (d + 1 : ℕ) ∧
    ∃ x : Fin d → 𝔤, U ⊔ (⨆ i : Fin d, U.map (dρ (x i))) = ⊤ }

/-- Definitional unfolding of `lieAddDiam`. -/
theorem lieAddDiam_def (dρ : 𝔤 →ₗ⁅K⁆ Module.End K V) (U : Submodule K V) :
    lieAddDiam dρ U = sInf { m : ℕ∞ | ∃ d : ℕ, m = (d + 1 : ℕ) ∧
      ∃ x : Fin d → 𝔤, U ⊔ (⨆ i : Fin d, U.map (dρ (x i))) = ⊤ } :=
  rfl

/-- An endomorphism of `V` lies in `mon(dρ(𝔤))` if it is a finite product `dρ(x_1) ⋯ dρ(x_r)`
for `r ≥ 0` (with `r = 0` giving `LinearMap.id`). -/
inductive IsLieMonomialOp (dρ : 𝔤 →ₗ⁅K⁆ Module.End K V) : Module.End K V → Prop where
  | id : IsLieMonomialOp dρ LinearMap.id
  | mul_left (x : 𝔤) {f : Module.End K V} (hf : IsLieMonomialOp dρ f) :
      IsLieMonomialOp dρ (dρ x ∘ₗ f)

theorem isLieMonomialOp_apply (dρ : 𝔤 →ₗ⁅K⁆ Module.End K V) (x : 𝔤) :
    IsLieMonomialOp dρ (dρ x) := by
  simpa using IsLieMonomialOp.mul_left x (IsLieMonomialOp.id (dρ := dρ))

/-- The monomial Lie-additive diameter `diam^{𝔤, mon}_+(V, U)` in `ℕ∞`, equal to the least
`m ≥ 1` such that `V = m_1(U) + ⋯ + m_m(U)` with each `m_i ∈ mon(dρ(𝔤))`. -/
noncomputable def monomialLieAddDiam (dρ : 𝔤 →ₗ⁅K⁆ Module.End K V) (U : Submodule K V) : ℕ∞ :=
  sInf { m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ m = k ∧
    ∃ op : Fin k → Module.End K V,
      (∀ i, IsLieMonomialOp dρ (op i)) ∧ (⨆ i : Fin k, U.map (op i)) = ⊤ }

/-- Definitional unfolding of `monomialLieAddDiam`. -/
theorem monomialLieAddDiam_def (dρ : 𝔤 →ₗ⁅K⁆ Module.End K V) (U : Submodule K V) :
    monomialLieAddDiam dρ U = sInf { m : ℕ∞ | ∃ k : ℕ, 1 ≤ k ∧ m = k ∧
      ∃ op : Fin k → Module.End K V,
        (∀ i, IsLieMonomialOp dρ (op i)) ∧ (⨆ i : Fin k, U.map (op i)) = ⊤ } :=
  rfl

/-- The monomial Lie-additive diameter is bounded above by the elementary Lie-additive
diameter: `diam^{𝔤, mon}_+(V, U) ≤ diam^{𝔤}_+(V, U)`. -/
theorem monomialLieAddDiam_le_lieAddDiam (dρ : 𝔤 →ₗ⁅K⁆ Module.End K V) (U : Submodule K V) :
    monomialLieAddDiam dρ U ≤ lieAddDiam dρ U := by
  refine sInf_le_sInf ?_
  rintro y ⟨d, rfl, x, hspan⟩
  let op : Fin (d + 1) → Module.End K V := Fin.cases LinearMap.id fun i ↦ dρ (x i)
  refine ⟨d + 1, by omega, rfl, op, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j ↦ isLieMonomialOp_apply dρ (x j)) i
    exact IsLieMonomialOp.id
  · have hsplit :
        (⨆ i : Fin (d + 1), U.map (op i)) =
          U.map (op 0) ⊔ ⨆ i : Fin d, U.map (op i.succ) := by
      apply le_antisymm
      · refine iSup_le fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact le_sup_left
        · exact le_sup_of_le_right (le_iSup (fun j : Fin d ↦ U.map (op j.succ)) j)
      · exact sup_le (le_iSup (fun i ↦ U.map (op i)) 0)
          (iSup_le fun j ↦ le_iSup (fun i ↦ U.map (op i)) j.succ)
    rw [hsplit]
    simpa [op] using hspan

private def shiftThreeEnd : Module.End ℂ (Fin 3 → ℂ) where
  toFun v := ![0, v 0, v 1]
  map_add' u v := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp
  map_smul' c v := by
    ext i
    fin_cases i
    · simp
    · simp
    · simp

private def shiftThreeLieHom : ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 3 → ℂ) where
  toFun c := c • shiftThreeEnd
  map_add' a b := add_smul a b shiftThreeEnd
  map_smul' a b := mul_smul a b shiftThreeEnd
  map_lie' {a b} := by
    have hab : ⁅a, b⁆ = (0 : ℂ) := by
      rw [Ring.lie_def, mul_comm, sub_self]
    rw [hab, zero_smul, Ring.lie_def]
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    change (0 : ℂ) = (a • shiftThreeEnd) ((b • shiftThreeEnd) v) i -
      (b • shiftThreeEnd) ((a • shiftThreeEnd) v) i
    simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
    fin_cases i
    · simp [shiftThreeEnd]
    · simp [shiftThreeEnd]
    · simp [shiftThreeEnd]
      ring

/-- Section 2.2 remark witness: unlike a group translate `U^g`, `dρ(x)(U)` can have strictly
smaller dimension than `U` because `dρ(x)` need not be invertible. -/
theorem exists_finrank_map_lie_lt :
    ∃ (dρ : ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 3 → ℂ)) (U : Submodule ℂ (Fin 3 → ℂ)) (x : ℂ),
      Module.finrank ℂ (U.map (dρ x)) < Module.finrank ℂ U := by
  refine ⟨shiftThreeLieHom, ⊤, 0, ?_⟩
  have hmap : (⊤ : Submodule ℂ (Fin 3 → ℂ)).map (shiftThreeLieHom 0) = ⊥ := by
    ext v
    simp [shiftThreeLieHom]
  rw [hmap, finrank_bot, _root_.finrank_top, Module.finrank_fin_fun]
  omega

/-- Section 2.2 remark witness (`[JezernikSpenko, Example 6.3]`): the monomial Lie-additive
diameter can be strictly smaller than the elementary Lie-additive diameter (here finite vs.
`⊤` for a cyclic nilpotent `1`-dimensional Lie algebra representation on `ℂ³`). -/
theorem exists_monomialLieAddDiam_lt_lieAddDiam :
    ∃ (dρ : ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 3 → ℂ)) (U : Submodule ℂ (Fin 3 → ℂ)),
      monomialLieAddDiam dρ U ≤ 3 ∧ lieAddDiam dρ U = ⊤ := by
  let e₀ : Fin 3 → ℂ := ![1, 0, 0]
  let U : Submodule ℂ (Fin 3 → ℂ) := Submodule.span ℂ {e₀}
  refine ⟨shiftThreeLieHom, U, ?_, ?_⟩
  · let op : Fin 3 → Module.End ℂ (Fin 3 → ℂ) :=
      ![LinearMap.id, shiftThreeLieHom 1, shiftThreeLieHom 1 ∘ₗ shiftThreeLieHom 1]
    refine sInf_le ⟨3, by omega, rfl, op, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact IsLieMonomialOp.id
      · exact isLieMonomialOp_apply shiftThreeLieHom 1
      · exact IsLieMonomialOp.mul_left 1 (isLieMonomialOp_apply shiftThreeLieHom 1)
    · apply top_le_iff.mp
      intro v _
      have he₀_mem : e₀ ∈ U := Submodule.subset_span rfl
      have h0 : e₀ ∈ ⨆ i : Fin 3, U.map (op i) :=
        Submodule.mem_iSup_of_mem (0 : Fin 3) ⟨e₀, he₀_mem, rfl⟩
      have h1 : (![0, 1, 0] : Fin 3 → ℂ) ∈ ⨆ i : Fin 3, U.map (op i) := by
        refine Submodule.mem_iSup_of_mem (1 : Fin 3) ⟨e₀, he₀_mem, ?_⟩
        ext j
        fin_cases j
        · simp [op, shiftThreeLieHom, shiftThreeEnd, e₀]
        · simp [op, shiftThreeLieHom, shiftThreeEnd, e₀]
        · simp [op, shiftThreeLieHom, shiftThreeEnd, e₀]
      have h2 : (![0, 0, 1] : Fin 3 → ℂ) ∈ ⨆ i : Fin 3, U.map (op i) := by
        refine Submodule.mem_iSup_of_mem (2 : Fin 3) ⟨e₀, he₀_mem, ?_⟩
        ext j
        fin_cases j
        · simp [op, shiftThreeLieHom, shiftThreeEnd, e₀]
        · simp [op, shiftThreeLieHom, shiftThreeEnd, e₀]
        · simp [op, shiftThreeLieHom, shiftThreeEnd, e₀]
      have hv_eq : v = v 0 • e₀ + v 1 • (![0, 1, 0] : Fin 3 → ℂ) +
          v 2 • (![0, 0, 1] : Fin 3 → ℂ) := by
        ext j
        fin_cases j
        · simp [e₀]
        · simp [e₀]
        · simp [e₀]
      rw [hv_eq]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
        (Submodule.smul_mem _ _ h2)
  · rw [lieAddDiam, sInf_eq_top]
    rintro m ⟨d, rfl, x, hspan⟩
    let W : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (LinearMap.proj (2 : Fin 3))
    have hUW : U ≤ W := by
      dsimp only [U]
      rw [Submodule.span_le]
      rintro _ rfl
      simp [W, e₀]
    have hmapW : ∀ c : ℂ, U.map (shiftThreeLieHom c) ≤ W := by
      intro c
      dsimp only [U]
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, rfl, rfl⟩
      simp [W, shiftThreeLieHom, shiftThreeEnd, e₀]
    have htop_le : (⊤ : Submodule ℂ (Fin 3 → ℂ)) ≤ W := by
      rw [← hspan]
      exact sup_le hUW (iSup_le fun i ↦ hmapW (x i))
    have hmem : (![0, 0, 1] : Fin 3 → ℂ) ∈ W := htop_le Submodule.mem_top
    have h01 : (1 : ℂ) = 0 := hmem
    exact False.elim (one_ne_zero h01)

end LieDiameter

end Papers.arxiv_2609_06023
