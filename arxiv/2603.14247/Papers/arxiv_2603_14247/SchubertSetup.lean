module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinmoy Datta, Tiasa Dutta, Trygve Johnsen,
   "Towards the characterization of minimum weight codewords of Schubert codes",
   arXiv:2603.14247 (v2), https://arxiv.org/abs/2603.14247v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Grassmannian.SchubertVariety
public import PaperLib.LinearAlgebra.Grassmannian.Decomposable
public import PaperLib.LinearAlgebra.Grassmannian.SchubertDecomposable
public import Papers.arxiv_2603_14247.StringDecomposition
public import Papers.arxiv_2603_14247.HyperplaneRestriction
public import Papers.arxiv_2603_14247.StrictContainment

import Mathlib.Algebra.Field.ZMod

/-!
# Section 2 Preliminaries, MWCC Conjecture, and Consecutive / String-Fiber Setup

Formalizes the Section 2 preliminary recalls and bridges (`\eqref{homcoor}`, `\eqref{pl2}`,
`\eqref{em}`, Remark `\label{reduction}`, Subsection `\ref{sec:sch}`, Subsection `\ref{sec:hyp}`,
Remark `\label{rem1:dec}`, Definition `\label{schdec}`), together with Section 3's MWCC conjecture
(`MWCCProp`), the unconditional consecutive-index case (Remark `\label{where}` (c) and Remark
`\label{trivialcases}` (I)), and Remark `\label{remnotcontain}` from Datta, Dutta, and Johnsen,
*Towards the characterization of minimum weight codewords of Schubert codes*, `arXiv:2603.14247v2`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2603_14247

open scoped Finset Grassmannian LinearAlgebra.Projectivization

/-! ### 1. Section 2 Preliminaries: Plücker Embedding, RREF, and Basis Dependence -/

section Section2Preliminaries

/-- Equations `\eqref{homcoor}`: homogeneous Plücker coordinates of `L : Grassmannian K ℓ V`
computed from any spanning linearly independent family `v : Fin ℓ → V` are the `ℓ × ℓ` minors of
its coordinate matrix with respect to `b`. -/
theorem plucker_homcoor_eq_minor {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (L : Grassmannian K ℓ V) {v : Fin ℓ → V}
    (hv : LinearIndependent K v) (hspan : Submodule.span K (Set.range v) = L.submodule)
    (s : Set.powersetCard (Fin m) ℓ) :
    Grassmannian.pluckerEmbedding L =
        Projectivization.mk K (exteriorPower.ιMulti K ℓ v)
          ((exteriorPower.ιMulti_ne_zero_iff (K := K) v).mpr hv) ∧
      (b.exteriorPower ℓ).repr (exteriorPower.ιMulti K ℓ v) s =
        TauCeti.plucker (fun i j ↦ b.repr (v i) j) s :=
  ⟨Grassmannian.pluckerEmbedding_eq_mk_of_span L hv hspan,
    Grassmannian.repr_exteriorPower_ιMulti_eq_plucker b v s⟩

/-- Equation `\eqref{pl2}`: Plücker coordinates of `L : Grassmannian K ℓ V` computed from its
canonical RREF basis `b.flagEchelon L.submodule (schubertIndex b L i)` equal the `ℓ × ℓ` minors
of `rrefMatrix b L`. -/
theorem plucker_rref_eq_minor {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (L : Grassmannian K ℓ V)
    (s : Set.powersetCard (Fin m) ℓ) :
    let v : Fin ℓ → V := fun i ↦ b.flagEchelon L.submodule (Grassmannian.schubertIndex b L i)
    LinearIndependent K v ∧
      Submodule.span K (Set.range v) = L.submodule ∧
      (b.exteriorPower ℓ).repr (exteriorPower.ιMulti K ℓ v) s =
        TauCeti.plucker (rrefMatrix b L) s := by
  have hcell := Grassmannian.mem_schubertCell_schubertIndex b L
  refine ⟨Grassmannian.linearIndependent_flagEchelon_of_mem_schubertCell hcell,
    Grassmannian.span_flagEchelon_of_mem_schubertCell hcell, ?_⟩
  rw [Grassmannian.repr_exteriorPower_ιMulti_eq_plucker]
  have hfn : (fun i j ↦ b.repr (b.flagEchelon L.submodule (Grassmannian.schubertIndex b L i)) j) =
      rrefMatrix b L :=
    funext fun i ↦ funext fun j ↦ (rrefMatrix_def b L i j).symm
  rw [hfn]

/-- Injectivity of the Plücker embedding `\cite[Theorem 5.2.1]{LB}`. -/
theorem pluckerEmbedding_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ : ℕ} :
    Function.Injective (Grassmannian.pluckerEmbedding (K := K) (ℓ := ℓ) (V := V)) :=
  Grassmannian.pluckerEmbedding_injective

/-- At `topSchubertIndex hℓm`, `schubertRREFSet b` equals the full image of `rrefMatrix b`. -/
theorem schubertRREFSet_top {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓm : ℓ ≤ m) :
    schubertRREFSet b (Grassmannian.topSchubertIndex hℓm) =
      Set.range (rrefMatrix (K := K) (V := V) (ℓ := ℓ) b) := by
  rw [schubertRREFSet_def, Grassmannian.schubertSubvariety_top, Set.image_univ]

/-- Equation `\eqref{em}`: natural bijection `Grassmannian K ℓ V ≃ Set.range (rrefMatrix b)`
obtained from `schubertSubvarietyEquivRREF` at `topSchubertIndex`. -/
noncomputable def grassmannianEquivRREF {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓm : ℓ ≤ m) :
    Grassmannian K ℓ V ≃ Set.range (rrefMatrix (K := K) (V := V) (ℓ := ℓ) b) :=
  let e₁ : (Set.univ : Set (Grassmannian K ℓ V)) ≃
      Grassmannian.schubertSubvariety b (Grassmannian.topSchubertIndex hℓm) :=
    { toFun := fun x ↦ ⟨x.1, (Grassmannian.schubertSubvariety_top b hℓm).symm ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, Set.mem_univ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e₂ : schubertRREFSet b (Grassmannian.topSchubertIndex hℓm) ≃
      Set.range (rrefMatrix (K := K) (V := V) (ℓ := ℓ) b) :=
    { toFun := fun x ↦ ⟨x.1, (schubertRREFSet_top b hℓm) ▸ x.2⟩
      invFun := fun x ↦ ⟨x.1, (schubertRREFSet_top b hℓm).symm ▸ x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (Equiv.Set.univ (Grassmannian K ℓ V)).symm.trans
    (e₁.trans ((schubertSubvarietyEquivRREF b (Grassmannian.topSchubertIndex hℓm)).trans e₂))

/-- Remark `\label{reduction}` (a), collineation part: a linear equivalence `e : V ≃ₗ[K] W` induces
the projective collineation `Projectivization.map (e.exteriorPower ℓ)` intertwining
`pluckerEmbedding`. -/
theorem pluckerEmbedding_mapEquiv {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {ℓ : ℕ} (e : V ≃ₗ[K] W) (L : Grassmannian K ℓ V) :
    Grassmannian.pluckerEmbedding (Grassmannian.mapEquiv e L) =
      Projectivization.map (e.exteriorPower ℓ).toLinearMap (e.exteriorPower ℓ).injective
        (Grassmannian.pluckerEmbedding L) :=
  Grassmannian.pluckerEmbedding_mapEquiv e L

/-- Remark `\label{reduction}` (a), basis-dependence witness: over `ZMod 2` on `Fin 2 → ZMod 2`
with `ℓ = 1` and `α = ![0]`, swapping the two standard basis vectors changes `Ω_α`. -/
theorem exists_bases_schubertSubvariety_ne :
    ∃ (b₁ b₂ : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2)) (α : Fin 1 ↪o Fin 2),
      Grassmannian.schubertSubvariety b₁ α ≠ Grassmannian.schubertSubvariety b₂ α := by
  let b₁ : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2) := Pi.basisFun (ZMod 2) (Fin 2)
  let b₂ : Module.Basis (Fin 2) (ZMod 2) (Fin 2 → ZMod 2) := b₁.reindex (Equiv.swap 0 1)
  let α : Fin 1 ↪o Fin 2 := OrderEmbedding.ofStrictMono ![0] fun i j hij ↦ by
    fin_cases i; fin_cases j; simp at hij
  refine ⟨b₁, b₂, α, fun hEq ↦ ?_⟩
  let L₁ : Grassmannian (ZMod 2) 1 (Fin 2 → ZMod 2) := Grassmannian.coordSubspace b₁ α
  have h1 : L₁ ∈ Grassmannian.schubertSubvariety b₁ α :=
    Grassmannian.schubertCell_subset_schubertSubvariety b₁ α
      (Grassmannian.coordSubspace_mem_schubertCell b₁ α)
  have h2 : L₁ ∈ Grassmannian.schubertSubvariety b₂ α := hEq ▸ h1
  have hdim := (Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag b₂ α L₁).mp h2 0
  have hL₁_sub : L₁.submodule = Submodule.span (ZMod 2) {b₁ 0} := by
    rw [Grassmannian.coordSubspace_submodule]
    congr 1; ext x
    simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i; exact hi.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
  have hb₂_flag : b₂.flag (α 0).succ = Submodule.span (ZMod 2) {b₁ 1} := by
    have hα0 : α 0 = 0 := rfl
    rw [hα0, Module.Basis.flag]
    congr 1; ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      have hi0 : i = 0 := Fin.ext (by
        have : i.castSucc < (0 : Fin 2).succ := hi
        rw [Fin.lt_def] at this; exact Nat.lt_one_iff.mp this)
      subst hi0
      simp [b₂]
    · rintro rfl
      refine ⟨0, Fin.castSucc_lt_succ, ?_⟩
      simp [b₂]
  have hdisj : L₁.submodule ⊓ b₂.flag (α 0).succ = ⊥ := by
    rw [hL₁_sub, hb₂_flag, eq_bot_iff]
    intro x ⟨hx0, hx1⟩
    have hx0' : x ∈ Submodule.span (ZMod 2) {b₁ 0} := hx0
    have hx1' : x ∈ Submodule.span (ZMod 2) {b₁ 1} := hx1
    rw [Submodule.mem_span_singleton] at hx0' hx1'
    rcases hx0' with ⟨c₀, rfl⟩
    rcases hx1' with ⟨c₁, hcx⟩
    have hc := congr_fun hcx 0
    simp only [b₁, Pi.basisFun_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      at hc
    have hc1 : c₁ * (Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 0 = 0 := by simp
    rw [hc1] at hc
    subst hc
    simp
  rw [hdisj, finrank_bot] at hdim
  omega

/-- Remark `\label{reduction}` (b): truncation equivalence between the Schubert subvariety in
`b.flag (α_{ℓ-1}).succ` and `schubertSubvariety b α`. -/
noncomputable def schubertSubvarietyTruncatedEquiv {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    Grassmannian.schubertSubvariety (Grassmannian.truncatedFlagBasis b hℓ α)
        (Grassmannian.truncatedSchubertIndex hℓ α) ≃
      Grassmannian.schubertSubvariety b α :=
  Grassmannian.schubertSubvarietyTruncatedEquiv b hℓ α

/-- Remark `\label{reduction}` (b): embedding `U := b.flag (α_{ℓ-1}).succ` into `V` identifies
`schubertSubvariety` on `U` with `schubertSubvariety b α`. -/
theorem map_schubertSubvariety_truncated {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (L' : Grassmannian K ℓ
      ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ)) :
    L'.map (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype
        (Submodule.injective_subtype _) ∈ Grassmannian.schubertSubvariety b α ↔
      L' ∈ Grassmannian.schubertSubvariety (Grassmannian.truncatedFlagBasis b hℓ α)
        (Grassmannian.truncatedSchubertIndex hℓ α) :=
  Grassmannian.map_schubertSubvariety_truncated b hℓ α L'

/-- Remark `\label{reduction}` (b): cardinality preservation under truncation to
`b.flag (α_{ℓ-1}).succ`. -/
theorem natCard_schubertSubvariety_truncated {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    Nat.card (Grassmannian.schubertSubvariety (Grassmannian.truncatedFlagBasis b hℓ α)
        (Grassmannian.truncatedSchubertIndex hℓ α)) =
      Nat.card (Grassmannian.schubertSubvariety b α) :=
  Nat.card_congr (Grassmannian.schubertSubvarietyTruncatedEquiv b hℓ α)

/-- Subsection `\ref{sec:sch}`: flag-intersection rank characterization of `schubertCell b α`. -/
theorem mem_schubertCell_iff_finrank_inf_flag {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (L : Grassmannian K ℓ V) :
    L ∈ Grassmannian.schubertCell b α ↔
      ∀ j : Fin (m + 1), Module.finrank K ↥(L.submodule ⊓ b.flag j) =
        (Finset.univ.filter fun i : Fin ℓ ↦ (α i).castSucc < j).card :=
  Grassmannian.mem_schubertCell_iff_finrank_inf_flag b α L

/-- Subsection `\ref{sec:sch}`: flag-intersection rank characterization of
`schubertSubvariety b α`. -/
theorem mem_schubertSubvariety_iff_finrank_inf_flag {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (L : Grassmannian K ℓ V) :
    L ∈ Grassmannian.schubertSubvariety b α ↔
      ∀ i : Fin ℓ, (i : ℕ) + 1 ≤ Module.finrank K ↥(L.submodule ⊓ b.flag (α i).succ) :=
  Grassmannian.mem_schubertSubvariety_iff_finrank_inf_flag b α L

/-- Equation `\eqref{commd1}` (membership form): `L ∈ Ω_α(b)` if and only if
`pluckerEmbedding L ∈ ℙ(W_α(b))`. -/
theorem mem_schubertSubvariety_iff_pluckerEmbedding {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (L : Grassmannian K ℓ V) :
    L ∈ Grassmannian.schubertSubvariety b α ↔
      Grassmannian.pluckerEmbedding L ∈
        (Grassmannian.pluckerSchubertSubspace b α).projectivization :=
  Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding b α L

/-- Equation `\eqref{commd1}` (image form):
`pluckerEmbedding '' Ω_α(b) = Set.range pluckerEmbedding ∩ ℙ(W_α(b))`. -/
theorem pluckerEmbedding_image_schubertSubvariety {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    Grassmannian.pluckerEmbedding '' Grassmannian.schubertSubvariety b α =
      Set.range (Grassmannian.pluckerEmbedding (K := K) (ℓ := ℓ) (V := V)) ∩
        ↑(Grassmannian.pluckerSchubertSubspace b α).projectivization := by
  ext x
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨L, hL, rfl⟩
    exact ⟨⟨L, rfl⟩, (Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding b α L).mp hL⟩
  · rintro ⟨⟨L, rfl⟩, hx⟩
    exact ⟨L, (Grassmannian.mem_schubertSubvariety_iff_pluckerEmbedding b α L).mpr hx, rfl⟩

/-- Non-degeneracy of `Ω_α(b)` in `ℙ^{k_α - 1} = ℙ(W_α(b))`. -/
theorem projectivizationSpan_pluckerEmbedding_schubertSubvariety {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) :
    Projectivization.Subspace.span
        (Grassmannian.pluckerEmbedding '' Grassmannian.schubertSubvariety b α) =
      (Grassmannian.pluckerSchubertSubspace b α).projectivization :=
  Grassmannian.projectivizationSpan_pluckerEmbedding_schubertSubvariety b α

end Section2Preliminaries

/-! ### 2. Subsection 2.3: Hyperplane Duality, Containment, and Decomposability -/

section Subsection23Hyperplanes

/-- Equation `\eqref{hypid}` (pairing on complementary exterior basis elements):
`wedgePairing vol hkl (b.exteriorPower k s) (b.exteriorPower l t)` vanishes unless `s` and `t` are
disjoint complements. -/
theorem wedgePairing_exteriorPower_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {k l : ℕ} (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hkl : k + l = Module.finrank K V)
    {ι : Type*} [LinearOrder ι] [Fintype ι] (b : Module.Basis ι K V)
    (s : Set.powersetCard ι k) (t : Set.powersetCard ι l) :
    exteriorPower.wedgePairing vol hkl (b.exteriorPower k s) (b.exteriorPower l t) =
      (Set.powersetCard.sign s : ℤˣ) • vol b.topVector •
        if Disjoint s.1 t.1 then (1 : K) else 0 :=
  exteriorPower.wedgePairing_exteriorPower_apply vol hkl b s t

/-- Equation `\eqref{hypid}` (hyperplane correspondence): every `IsSchubertHyperplane b α P`
arises as `wedgeHyperplane vol hpℓ z ⊓ ℙ(W_α(b))` for some `z : ⋀^(m - ℓ) V` not
wedge-annihilating `Ω_α(b)`. -/
theorem isSchubertHyperplane_iff_exists_wedgeHyperplane {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) (hpℓ : (m - ℓ) + ℓ = Module.finrank K V)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    Grassmannian.IsSchubertHyperplane b α P ↔
      ∃ z : ⋀[K]^(m - ℓ) V,
        (∃ L ∈ Grassmannian.schubertSubvariety b α, ¬ Grassmannian.WedgeAnnihilates z L) ∧
        P = Grassmannian.wedgeHyperplane vol hpℓ z ⊓
          (Grassmannian.pluckerSchubertSubspace b α).projectivization :=
  Grassmannian.isSchubertHyperplane_iff_exists_wedgeHyperplane b α vol hpℓ P

/-- Subsection `\ref{sec:hyp}` (L285–288): a projective subspace `P` of `ℙ(⋀^ℓ V)` contains
`Ω_α(b)` if and only if `W_α(b) ≤ P.submodule`. -/
theorem hyperplane_subset_schubert_iff_pluckerSchubertSubspace_le {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    (∀ L ∈ Grassmannian.schubertSubvariety b α, Grassmannian.pluckerEmbedding L ∈ P) ↔
      Grassmannian.pluckerSchubertSubspace b α ≤ P.submodule := by
  have himg : (∀ L ∈ Grassmannian.schubertSubvariety b α, Grassmannian.pluckerEmbedding L ∈ P) ↔
      Grassmannian.pluckerEmbedding '' Grassmannian.schubertSubvariety b α ⊆ P := by
    simp only [Set.subset_def, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    rfl
  rw [himg, ← Projectivization.Subspace.span_le_subspace_iff,
    Grassmannian.projectivizationSpan_pluckerEmbedding_schubertSubvariety,
    ← Projectivization.Subspace.submodule.le_iff_le,
    Projectivization.Subspace.submodule.apply_symm_apply]

/-- Subsection `\ref{sec:hyp}` (L285–288): if a hyperplane `H` of `ℙ(⋀^ℓ V)` does not contain
`Ω_α(b)`, then its restriction `H ⊓ ℙ(W_α(b))` is a Schubert hyperplane of `Ω_α(b)`. -/
theorem isSchubertHyperplane_inf_of_not_subset_schubert {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    {H : Projectivization.Subspace K (⋀[K]^ℓ V)} (hH : H ⋖ ⊤)
    (hnot : ¬ ∀ L ∈ Grassmannian.schubertSubvariety b α, Grassmannian.pluckerEmbedding L ∈ H) :
    Grassmannian.IsSchubertHyperplane b α
      (H ⊓ (Grassmannian.pluckerSchubertSubspace b α).projectivization) := by
  rw [hyperplane_subset_schubert_iff_pluckerSchubertSubspace_le] at hnot
  have hnotP : ¬ (Grassmannian.pluckerSchubertSubspace b α).projectivization ≤ H := fun hle ↦
    hnot <| by
      rw [← Projectivization.Subspace.submodule.le_iff_le,
        Projectivization.Subspace.submodule.apply_symm_apply] at hle
      exact hle
  exact Grassmannian.isSchubertHyperplane_inf_of_isCoatom b α hH hnotP

/-- Remark `\label{rem1:dec}` (a): a nonzero `p`-vector `z : ⋀[K]^p V` (`1 ≤ p`) is decomposable
if and only if its annihilator subspace has dimension `p`. -/
theorem isDecomposable_iff_finrank_annihilatorSubspace_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {p : ℕ} (hp : 1 ≤ p)
    {z : ⋀[K]^p V} (hz : z ≠ 0) :
    exteriorPower.IsDecomposable z ↔
      Module.finrank K (exteriorPower.annihilatorSubspace z) = p :=
  exteriorPower.isDecomposable_iff_finrank_annihilatorSubspace_eq hp hz

/-- Remark `\label{rem1:dec}` (b), vector form: when `1 < m = dim V`, every nonzero
`(m - 1)`-vector `z : ⋀[K]^(m - 1) V` is decomposable. -/
theorem isDecomposable_of_finrank_eq_succ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {m : ℕ} (hm : 1 < m) (hV : Module.finrank K V = m)
    {z : ⋀[K]^(m - 1) V} (hz : z ≠ 0) :
    exteriorPower.IsDecomposable z :=
  exteriorPower.isDecomposable_of_finrank_eq_succ (by omega : 1 ≤ m - 1) (by omega) hz

private lemma exists_volumeForm_setup {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} (b : Module.Basis (Fin m) K V) :
    Nonempty (⋀[K]^(Module.finrank K V) V ≃ₗ[K] K) := by
  have hfin : Module.finrank K V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  exact ⟨(LinearEquiv.ofEq _ _ (congrArg (fun d ↦ ⋀[K]^d V) hfin)).trans b.exteriorPowerTopEquiv⟩

/-- Remark `\label{rem1:dec}` (b), hyperplane form: when `ℓ = 1` and `1 < m`, every
`IsSchubertHyperplane b α P` is `IsSchubertDecomposableHyperplane b α P`. -/
theorem isSchubertDecomposableHyperplane_of_fin_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {m : ℕ} (hm : 1 < m) (b : Module.Basis (Fin m) K V) (α : Fin 1 ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^1 V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P) :
    Grassmannian.IsSchubertDecomposableHyperplane b α P := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hfin : Module.finrank K V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hp1 : (m - 1) + 1 = Module.finrank K V := by omega
  let vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K := (exists_volumeForm_setup b).some
  rcases (Grassmannian.isSchubertHyperplane_iff_exists_wedgeHyperplane b α vol hp1 P).mp hP with
    ⟨z, ⟨L₀, _, hwa⟩, hPeq⟩
  have hz0 : z ≠ 0 := fun h0 ↦ hwa (h0 ▸ Grassmannian.wedgeAnnihilates_zero L₀)
  have hdec : exteriorPower.IsDecomposable z :=
    isDecomposable_of_finrank_eq_succ hm hfin hz0
  have hblk_empty : Grassmannian.schubertBlockEnds α = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    rcases (Grassmannian.mem_schubertBlockEnds_iff.mp hi) with ⟨hlt, _⟩
    have := i.isLt
    omega
  refine (Grassmannian.isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane
    b α vol hp1 P).mpr ⟨hP, z, (Grassmannian.isSchubertDecomposableElem_iff b α z).mpr
      ⟨hdec, fun i hi ↦ absurd (hblk_empty ▸ hi) (Finset.notMem_empty i)⟩, hPeq⟩

/-- Definition `\label{schdec}`: unique block decomposition of a nonempty Schubert index `α`. -/
theorem exists_unique_schubertBlockEnd_decomp {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    ∃! S : Finset (Fin ℓ),
      ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ ∈ S ∧
      (∀ i : Fin ℓ, (hi : i.1 + 1 < ℓ) → i ∉ S → (α ⟨i.1 + 1, hi⟩ : ℕ) = (α i : ℕ) + 1) ∧
      (∀ i ∈ S, ∀ hi : i.1 + 1 < ℓ, (α i : ℕ) + 2 ≤ (α ⟨i.1 + 1, hi⟩ : ℕ)) :=
  Grassmannian.exists_unique_schubertBlockEnd_decomp hℓ α

/-- Definition `\label{schdec}`: characterization of `IsSchubertDecomposableElem`. -/
theorem isSchubertDecomposableElem_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) (z : ⋀[K]^(m - ℓ) V) :
    Grassmannian.IsSchubertDecomposableElem b α z ↔
      exteriorPower.IsDecomposable z ∧
        ∀ i ∈ Grassmannian.schubertBlockEnds α,
          Module.finrank K ↥(exteriorPower.annihilatorSubspace z ⊓ b.flag (α i).succ) =
            (α i : ℕ) - (i : ℕ) :=
  Grassmannian.isSchubertDecomposableElem_iff b α z

/-- Definition `\label{schdec}`: wedge-hyperplane characterization of
`IsSchubertDecomposableHyperplane`. -/
theorem isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V)
    (α : Fin ℓ ↪o Fin m) (vol : ⋀[K]^(Module.finrank K V) V ≃ₗ[K] K)
    (hpℓ : (m - ℓ) + ℓ = Module.finrank K V)
    (P : Projectivization.Subspace K (⋀[K]^ℓ V)) :
    Grassmannian.IsSchubertDecomposableHyperplane b α P ↔
      Grassmannian.IsSchubertHyperplane b α P ∧
        ∃ z : ⋀[K]^(m - ℓ) V,
          Grassmannian.IsSchubertDecomposableElem b α z ∧
          P = Grassmannian.wedgeHyperplane vol hpℓ z ⊓
            (Grassmannian.pluckerSchubertSubspace b α).projectivization :=
  Grassmannian.isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane b α vol hpℓ P

/-- Definition `\label{schdec}`: truncation invariance of `IsSchubertDecomposableHyperplane` to
`b.flag (α_{ℓ-1}).succ`. -/
theorem isSchubertDecomposableHyperplane_truncated_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    (P' : Projectivization.Subspace K
      (⋀[K]^ℓ ↥(b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ))) :
    Grassmannian.IsSchubertDecomposableHyperplane b α
        (Projectivization.Subspace.span
          (Projectivization.map (exteriorPower.map ℓ
            (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype)
            (exteriorPower.map_injective_field (Submodule.injective_subtype _)) '' P')) ↔
      Grassmannian.IsSchubertDecomposableHyperplane (Grassmannian.truncatedFlagBasis b hℓ α)
        (Grassmannian.truncatedSchubertIndex hℓ α) P' :=
  Grassmannian.isSchubertDecomposableHyperplane_truncated_iff b hℓ α P'

end Subsection23Hyperplanes

/-! ### 3. Section 3: MWCC Conjecture, Consecutive Case, and Remark `\label{remnotcontain}` -/

section Section3Setup

/-- Conjecture `\label{conj}` (MWCC, Ghorpade–Singh): every Schubert hyperplane `P` of `Ω_α(b)`
meeting `Ω_α(b)` in `|Ω_α(b)| - q^{δ(α)}` points is Schubert decomposable. -/
def MWCCProp (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) : Prop :=
  ∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
    Grassmannian.IsSchubertHyperplane b α P →
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α →
    Grassmannian.IsSchubertDecomposableHyperplane b α P

/-- Definitional unfolding of `MWCCProp`. -/
theorem mwccProp_def (K V : Type*) [Field K] [Fintype K] [AddCommGroup V] [Module K V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m) :
    MWCCProp K V b α =
      (∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
        Grassmannian.IsSchubertHyperplane b α P →
        Nat.card {L : Grassmannian K ℓ V //
            L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
          Nat.card (Grassmannian.schubertSubvariety b α) -
            Fintype.card K ^ Grassmannian.schubertDim α →
        Grassmannian.IsSchubertDecomposableHyperplane b α P) := by rfl

/-- Unfolding equivalence for `MWCCProp`. -/
theorem mwccProp_iff {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} {b : Module.Basis (Fin m) K V} {α : Fin ℓ ↪o Fin m} :
    MWCCProp K V b α ↔
      ∀ P : Projectivization.Subspace K (⋀[K]^ℓ V),
        Grassmannian.IsSchubertHyperplane b α P →
        Nat.card {L : Grassmannian K ℓ V //
            L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
          Nat.card (Grassmannian.schubertSubvariety b α) -
            Fintype.card K ^ Grassmannian.schubertDim α →
        Grassmannian.IsSchubertDecomposableHyperplane b α P := Iff.rfl

private lemma pluckerSchubertSubspace_truncated_map_eq {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    (Grassmannian.pluckerSchubertSubspace (Grassmannian.truncatedFlagBasis b hℓ α)
        (Grassmannian.truncatedSchubertIndex hℓ α)).map
        (exteriorPower.map ℓ
          (b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ).subtype) =
      Grassmannian.pluckerSchubertSubspace b α := by
  let lastIdx : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let r := (α lastIdx : ℕ) + 1
  rw [Grassmannian.pluckerSchubertSubspace_def, Grassmannian.pluckerSchubertSubspace_def,
    Submodule.map_span]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, exists_exists_and_eq_and]
  constructor
  · rintro ⟨β', hβ', rfl⟩
    let β : Fin ℓ ↪o Fin m := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(β' i : ℕ), by have := (β' i).isLt; have := (α lastIdx).isLt; omega⟩)
      (fun i j hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (β'.lt_iff_lt.mpr hij)))
    refine ⟨β, fun i ↦ Fin.le_iff_val_le_val.mpr ?_, ?_⟩
    · change (β' i : ℕ) ≤ (α i : ℕ)
      have h1 := Fin.le_iff_val_le_val.mp (hβ' i)
      rwa [Grassmannian.val_truncatedSchubertIndex] at h1
    · rw [exteriorPower.basis_apply, exteriorPower.basis_apply,
        exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      congr 1; ext i; simp [Grassmannian.coe_truncatedFlagBasis, β]; rfl
  · rintro ⟨β, hβα, rfl⟩
    let β' : Fin ℓ ↪o Fin r := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(β i : ℕ), Nat.lt_succ_of_le ((Fin.le_iff_val_le_val.mp (hβα i)).trans
        (Fin.le_iff_val_le_val.mp (α.monotone (Fin.le_iff_val_le_val.mpr
          (Nat.le_pred_of_lt i.isLt)))))⟩)
      (fun i j hij ↦ Fin.lt_def.mpr (Fin.lt_def.mp (β.lt_iff_lt.mpr hij)))
    refine ⟨β', fun i ↦ Fin.le_iff_val_le_val.mpr ?_, ?_⟩
    · rw [Grassmannian.val_truncatedSchubertIndex]
      exact Fin.le_iff_val_le_val.mp (hβα i)
    · rw [exteriorPower.basis_apply, exteriorPower.basis_apply,
        exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      congr 1; ext i; simp [Grassmannian.coe_truncatedFlagBasis, β']; rfl

private lemma span_map_submodule_eq {K U E : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup E] [Module K E] (f : U →ₗ[K] E) (hf : Function.Injective f)
    (P' : Projectivization.Subspace K U) :
    (Projectivization.Subspace.span (Projectivization.map f hf '' P')).submodule =
      P'.submodule.map f := by
  refine le_antisymm ?_ ?_
  · rw [← Projectivization.Subspace.submodule.apply_symm_apply (P'.submodule.map f),
      Projectivization.Subspace.submodule.le_iff_le]
    change Projectivization.Subspace.span (Projectivization.map f hf '' P') ≤
      (P'.submodule.map f).projectivization
    rw [Projectivization.Subspace.span_le_subspace_iff]
    rintro _ ⟨Q, hQ, rfl⟩
    induction Q using Projectivization.ind with | h u hu =>
    rw [Projectivization.map_mk, SetLike.mem_coe, Submodule.mk_mem_projectivization_iff]
    exact Submodule.mem_map_of_mem ((Projectivization.Subspace.mem_submodule_iff _ hu).mpr hQ)
  · rw [Submodule.map_le_iff_le_comap]
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · exact Submodule.zero_mem _
    · rw [Submodule.mem_comap, Projectivization.Subspace.mem_submodule_iff _ (fun h ↦
          hu0 (hf (h.trans (map_zero f).symm))), ← Projectivization.map_mk f hf u hu0]
      exact Projectivization.Subspace.subset_span _
        ⟨Projectivization.mk K u hu0,
          (Projectivization.Subspace.mem_submodule_iff _ hu0).mp hu, rfl⟩

private noncomputable def restrictToTruncatedFlag {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ : ℕ} (U : Submodule K V) (L : Grassmannian K ℓ V) (hLU : L.submodule ≤ U) :
    Grassmannian K ℓ U :=
  have hmap : (L.submodule.comap U.subtype).map U.subtype = L.submodule := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hLU]
  have hfin : Module.finrank K (L.submodule.comap U.subtype) = ℓ := by
    have h := LinearEquiv.finrank_eq
      ((L.submodule.comap U.subtype).equivMapOfInjective U.subtype U.injective_subtype)
    rw [hmap, L.finrank_submodule] at h
    exact h
  have hfin_dim : FiniteDimensional K (L.submodule.comap U.subtype) := by
    have e := (L.submodule.comap U.subtype).equivMapOfInjective U.subtype U.injective_subtype
    have : FiniteDimensional K ((L.submodule.comap U.subtype).map U.subtype) := by
      rw [hmap]
      infer_instance
    exact e.symm.finiteDimensional
  ⟨L.submodule.comap U.subtype, hfin_dim, hfin⟩

private lemma restrictToTruncatedFlag_submodule {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ : ℕ} (U : Submodule K V) (L : Grassmannian K ℓ V) (hLU : L.submodule ≤ U) :
    (restrictToTruncatedFlag U L hLU).submodule = L.submodule.comap U.subtype := by
  rw [Grassmannian.submodule_def]
  rfl

/-- Truncation of a Schubert hyperplane `P` of `Ω_α(b)` to `b.flag (α_{ℓ-1}).succ`. -/
theorem exists_truncated_hyperplane {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P) :
    let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
    let f : ⋀[K]^ℓ U →ₗ[K] ⋀[K]^ℓ V := exteriorPower.map ℓ U.subtype
    let hf : Function.Injective f := exteriorPower.map_injective_field U.injective_subtype
    ∃ P' : Projectivization.Subspace K (⋀[K]^ℓ U),
      P = Projectivization.Subspace.span (Projectivization.map f hf '' P') ∧
      Grassmannian.IsSchubertHyperplane (Grassmannian.truncatedFlagBasis b hℓ α)
        (Grassmannian.truncatedSchubertIndex hℓ α) P' ∧
      Nat.card {L : Grassmannian K ℓ V //
          L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} =
        Nat.card {L' : Grassmannian K ℓ U //
          L' ∈ Grassmannian.schubertSubvariety (Grassmannian.truncatedFlagBasis b hℓ α)
            (Grassmannian.truncatedSchubertIndex hℓ α) ∧
            Grassmannian.pluckerEmbedding L' ∈ P'} := by
  intro U f hf
  let P' : Projectivization.Subspace K (⋀[K]^ℓ U) := (P.submodule.comap f).projectivization
  have hP_le : P.submodule ≤ LinearMap.range f := by
    have h1 := ((Grassmannian.isSchubertHyperplane_iff_covBy_submodule b α P).mp hP).1.le
    rw [← pluckerSchubertSubspace_truncated_map_eq b hℓ α] at h1
    exact le_trans h1 LinearMap.map_le_range
  have hP_eq : P = Projectivization.Subspace.span (Projectivization.map f hf '' P') := by
    apply Projectivization.Subspace.submodule.injective
    rw [span_map_submodule_eq f hf P', Projectivization.Subspace.submodule.apply_symm_apply,
      Submodule.map_comap_eq, inf_eq_right.mpr hP_le]
  have hP' : Grassmannian.IsSchubertHyperplane (Grassmannian.truncatedFlagBasis b hℓ α)
      (Grassmannian.truncatedSchubertIndex hℓ α) P' :=
    (Grassmannian.isSchubertHyperplane_truncated_iff b hℓ α P').mp (hP_eq ▸ hP)
  have : FiniteDimensional K U := Module.Finite.of_basis (Grassmannian.truncatedFlagBasis b hℓ α)
  have hmem_iff : ∀ L' : Grassmannian K ℓ U,
      Grassmannian.pluckerEmbedding (L'.map U.subtype U.injective_subtype) ∈ P ↔
        Grassmannian.pluckerEmbedding L' ∈ P' := fun L' ↦ by
    rw [Grassmannian.pluckerEmbedding_map]
    induction Grassmannian.pluckerEmbedding L' using Projectivization.ind with | h v hv =>
    rw [Projectivization.map_mk, ← Projectivization.Subspace.mem_submodule_iff P,
      ← Projectivization.Subspace.mem_submodule_iff P' hv,
      Projectivization.Subspace.submodule.apply_symm_apply, Submodule.mem_comap]
  let e : {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≃
      {L' : Grassmannian K ℓ U //
        L' ∈ Grassmannian.schubertSubvariety (Grassmannian.truncatedFlagBasis b hℓ α)
          (Grassmannian.truncatedSchubertIndex hℓ α) ∧
          Grassmannian.pluckerEmbedding L' ∈ P'} :=
    { toFun := fun ⟨L, hLα, hLP⟩ ↦
        have hLU : L.submodule ≤ U :=
          Grassmannian.submodule_le_flag_of_mem_schubertSubvariety hℓ hLα
        let L' := restrictToTruncatedFlag U L hLU
        have hmap : L'.map U.subtype U.injective_subtype = L := by
          apply Grassmannian.ext
          rw [Grassmannian.map_submodule, restrictToTruncatedFlag_submodule, Submodule.map_comap_eq,
            Submodule.range_subtype, inf_eq_right.mpr hLU]
        have hL'α : L' ∈ Grassmannian.schubertSubvariety (Grassmannian.truncatedFlagBasis b hℓ α)
            (Grassmannian.truncatedSchubertIndex hℓ α) :=
          (Grassmannian.map_schubertSubvariety_truncated b hℓ α L').mp (hmap ▸ hLα)
        ⟨L', hL'α, (hmem_iff L').mp (hmap ▸ hLP)⟩
      invFun := fun ⟨L', hL'α, hL'P⟩ ↦
        ⟨L'.map U.subtype U.injective_subtype,
          (Grassmannian.map_schubertSubvariety_truncated b hℓ α L').mpr hL'α,
          (hmem_iff L').mpr hL'P⟩
      left_inv := fun ⟨L, hLα, hLP⟩ ↦ by
        apply Subtype.ext
        apply Grassmannian.ext
        rw [Grassmannian.map_submodule, restrictToTruncatedFlag_submodule]
        exact Submodule.map_comap_eq_of_le
          (by rw [Submodule.range_subtype]
              exact Grassmannian.submodule_le_flag_of_mem_schubertSubvariety hℓ hLα)
      right_inv := fun ⟨L', hL'α, hL'P⟩ ↦ by
        apply Subtype.ext
        apply Grassmannian.ext
        rw [restrictToTruncatedFlag_submodule, Grassmannian.map_submodule]
        exact Submodule.comap_map_eq_of_injective U.injective_subtype _ }
  exact ⟨P', hP_eq, hP', Nat.card_congr e⟩

private lemma truncatedSchubertIndex_eq_top_of_isConsecutive {ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    {α : Fin ℓ ↪o Fin m} (hcons : IsConsecutive α) :
    let r := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1
    have hℓr : ℓ ≤ r := by
      have h := Grassmannian.val_le_orderEmbedding_apply α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
      dsimp only at h
      omega
    Grassmannian.truncatedSchubertIndex hℓ α = Grassmannian.topSchubertIndex hℓr := by
  intro r hℓr
  have hstep : ∀ d : ℕ, ∀ hd : d < ℓ,
      (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) = (α ⟨d, hd⟩ : ℕ) + (ℓ - 1 - d) := by
    intro d hd
    have heq : ℓ - 1 = d + (ℓ - 1 - d) := by omega
    have hrec : ∀ t : ℕ, ∀ ht : d + t < ℓ,
        (α ⟨d + t, ht⟩ : ℕ) = (α ⟨d, hd⟩ : ℕ) + t := by
      intro t; induction t with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have h1 := (isConsecutive_def α).mp hcons ⟨d + k, by omega⟩ hk
        have hidx1 : (⟨(⟨d + k, by omega⟩ : Fin ℓ).1 + 1, hk⟩ : Fin ℓ) =
            ⟨d + (k + 1), hk⟩ := Fin.ext (by dsimp; omega)
        rw [hidx1] at h1
        rw [h1, ih (by omega)]; ring
    have hdt := hrec (ℓ - 1 - d) (by omega)
    have hidx : (⟨d + (ℓ - 1 - d), by omega⟩ : Fin ℓ) = ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ :=
      Fin.ext heq.symm
    rwa [hidx] at hdt
  ext i
  rw [Grassmannian.val_truncatedSchubertIndex, Grassmannian.topSchubertIndex_apply]
  have h1 := hstep i.1 i.isLt
  rw [Fin.eta i i.isLt] at h1
  have hi_lt : (i : ℕ) < ℓ := i.isLt
  change (α i : ℕ) = ((α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1) - ℓ + (i : ℕ)
  omega

private lemma pluckerSchubertSubspace_top_eq_top {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (hℓm : ℓ ≤ m) :
    Grassmannian.pluckerSchubertSubspace b (Grassmannian.topSchubertIndex hℓm) = ⊤ := by
  rw [Grassmannian.pluckerSchubertSubspace_def]
  have himg : ((fun β ↦ b.exteriorPower ℓ (Set.powersetCard.ofFinEmbEquiv β)) ''
      {β : Fin ℓ ↪o Fin m | β ≤ Grassmannian.topSchubertIndex hℓm}) =
      Set.range (b.exteriorPower ℓ) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨β, _, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨Set.powersetCard.ofFinEmbEquiv.symm s, Grassmannian.le_topSchubertIndex hℓm _,
        by simp⟩
  rw [himg, (b.exteriorPower ℓ).span_eq]

private lemma schubertBlockEnds_top_eq_empty {ℓ m : ℕ} (hℓm : ℓ ≤ m) :
    Grassmannian.schubertBlockEnds (Grassmannian.topSchubertIndex hℓm) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro i hi
  rcases Grassmannian.mem_schubertBlockEnds_iff.mp hi with ⟨h1, h2⟩
  rw [Grassmannian.topSchubertIndex_apply, Grassmannian.topSchubertIndex_apply] at h2
  dsimp only at h2
  omega

/-- Schubert dimension is preserved under truncation to `b.flag (α_{ℓ-1}).succ`. -/
theorem schubertDim_truncated_eq {ℓ m : ℕ} (hℓ : 0 < ℓ) (α : Fin ℓ ↪o Fin m) :
    Grassmannian.schubertDim (Grassmannian.truncatedSchubertIndex hℓ α) =
      Grassmannian.schubertDim α := by
  rw [Grassmannian.schubertDim_def, Grassmannian.schubertDim_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Grassmannian.val_truncatedSchubertIndex]

private lemma projectivization_top_eq_top {K E : Type*} [Field K] [AddCommGroup E] [Module K E] :
    (⊤ : Submodule K E).projectivization = ⊤ :=
  Projectivization.Subspace.submodule.injective
    (by rw [Projectivization.Subspace.submodule.apply_symm_apply, OrderIso.map_top])

private lemma subspace_inf_top {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (A : Projectivization.Subspace K E) : A ⊓ ⊤ = A :=
  Projectivization.Subspace.submodule.injective
    (by rw [Projectivization.Subspace.submodule_inf, OrderIso.map_top, inf_top_eq])

/-- Remark `\label{where}` (c) & Remark `\label{trivialcases}` (I), upper bound: for any finite
field `K`, `1 ≤ ℓ ≤ m`, and consecutive `α : Fin ℓ ↪o Fin m`, every Schubert hyperplane section of
`Ω_α(b)` has cardinality at most `|Ω_α(b)| - |K|^{δ(α)}`. -/
theorem card_schubertSection_le_of_isConsecutive {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V)
    {α : Fin ℓ ↪o Fin m} (hcons : IsConsecutive α)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P) :
    Nat.card {L : Grassmannian K ℓ V //
        L ∈ Grassmannian.schubertSubvariety b α ∧ Grassmannian.pluckerEmbedding L ∈ P} ≤
      Nat.card (Grassmannian.schubertSubvariety b α) -
        Fintype.card K ^ Grassmannian.schubertDim α := by
  let r := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1
  have hℓr : ℓ ≤ r := by
    have h := Grassmannian.val_le_orderEmbedding_apply α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
    dsimp only at h
    omega
  let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
  let bU := Grassmannian.truncatedFlagBasis b hℓ α
  let αU := Grassmannian.truncatedSchubertIndex hℓ α
  have hαU : αU = Grassmannian.topSchubertIndex hℓr :=
    truncatedSchubertIndex_eq_top_of_isConsecutive hℓ hcons
  rcases exists_truncated_hyperplane b hℓ α hP with ⟨P', _, hP', hcardP⟩
  rw [hcardP, ← natCard_schubertSubvariety_truncated b hℓ α, ← schubertDim_truncated_eq hℓ α]
  change Nat.card {L' : Grassmannian K ℓ U //
      L' ∈ Grassmannian.schubertSubvariety bU αU ∧ Grassmannian.pluckerEmbedding L' ∈ P'} ≤
    Nat.card (Grassmannian.schubertSubvariety bU αU) -
      Fintype.card K ^ Grassmannian.schubertDim αU
  have : FiniteDimensional K U := Module.Finite.of_basis bU
  have hfinU : Module.finrank K U = r := by rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
  have hsub_top : Grassmannian.schubertSubvariety bU αU = Set.univ := by
    rw [hαU, Grassmannian.schubertSubvariety_top bU hℓr]
  have hpl_top : Grassmannian.pluckerSchubertSubspace bU αU = ⊤ := by
    rw [hαU, pluckerSchubertSubspace_top_eq_top bU hℓr]
  have hdim_eq : Grassmannian.schubertDim αU = ℓ * (r - ℓ) := by
    rw [hαU, Grassmannian.schubertDim_topSchubertIndex hℓr]
  rcases eq_or_lt_of_le hℓr with hreq | hlt
  · have hsub_ss : Subsingleton (Grassmannian K ℓ U) :=
      Grassmannian.subsingleton_of_finrank_le (by rw [hfinU, hreq])
    have : Unique (Grassmannian K ℓ U) :=
      ⟨⟨Grassmannian.coordSubspace bU αU⟩, fun L' ↦ Subsingleton.elim L' _⟩
    have hcard_univ : Nat.card (Grassmannian.schubertSubvariety bU αU) = 1 := by
      rw [hsub_top, Nat.card_congr (Equiv.Set.univ _), Nat.card_unique]
    have hdim0 : Grassmannian.schubertDim αU = 0 := by rw [hdim_eq, ← hreq, Nat.sub_self, mul_zero]
    have hfin_ext : Module.finrank K (⋀[K]^ℓ U) = 1 := by
      rw [Module.finrank_eq_card_basis (bU.exteriorPower ℓ), ← Nat.card_eq_fintype_card,
        Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
      change r.choose ℓ = 1
      rw [← hreq, Nat.choose_self]
    have hcov := (Grassmannian.isSchubertHyperplane_iff_covBy_submodule bU αU P').mp hP'
    rw [hpl_top] at hcov
    have hP'_bot : P'.submodule = ⊥ := by
      have hlt_sub :
          Module.finrank K P'.submodule < Module.finrank K (⊤ : Submodule K (⋀[K]^ℓ U)) :=
        Submodule.finrank_lt_finrank_of_lt hcov.1
      rw [finrank_top, hfin_ext] at hlt_sub
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hP'_empty : IsEmpty {L' : Grassmannian K ℓ U //
        L' ∈ Grassmannian.schubertSubvariety bU αU ∧ Grassmannian.pluckerEmbedding L' ∈ P'} := by
      refine ⟨fun ⟨L', _, hmem⟩ ↦ ?_⟩
      induction hpl : Grassmannian.pluckerEmbedding L' using Projectivization.ind with | h v hv =>
      have hv0 : v ∈ P'.submodule := by
        rw [Projectivization.Subspace.mem_submodule_iff P' hv, ← hpl]
        exact hmem
      rw [hP'_bot, Submodule.mem_bot] at hv0
      exact hv hv0
    rw [Nat.card_of_isEmpty, hcard_univ, hdim0, pow_zero, Nat.sub_self]
  · have hpℓU : (r - ℓ) + ℓ = Module.finrank K U := by rw [hfinU]; omega
    let volU : ⋀[K]^(Module.finrank K U) U ≃ₗ[K] K := (exists_volumeForm_setup bU).some
    rcases (Grassmannian.isSchubertHyperplane_iff_exists_wedgeHyperplane bU αU volU hpℓU P').mp hP'
      with ⟨z', ⟨L₀, _, hwa⟩, hP'eq⟩
    have hz0 : z' ≠ 0 := fun h0 ↦ hwa (h0 ▸ Grassmannian.wedgeAnnihilates_zero L₀)
    have heq : {L' : Grassmannian K ℓ U //
          L' ∈ Grassmannian.schubertSubvariety bU αU ∧ Grassmannian.pluckerEmbedding L' ∈ P'} ≃
        {L' : Grassmannian K ℓ U // Grassmannian.WedgeAnnihilates z' L'} :=
      Equiv.subtypeEquivRight fun L' ↦ by
        have hmem_univ : L' ∈ Grassmannian.schubertSubvariety bU αU := hsub_top ▸ Set.mem_univ L'
        rw [iff_true_intro hmem_univ, true_and, hP'eq, hpl_top, projectivization_top_eq_top,
          subspace_inf_top, Grassmannian.pluckerEmbedding_mem_wedgeHyperplane_iff]
    rw [Nat.card_congr heq, hsub_top, Nat.card_congr (Equiv.Set.univ _), hdim_eq]
    exact Grassmannian.card_wedgeAnnihilates_le hℓ (hfinU ▸ hlt) hpℓU hz0

private lemma isDecomposable_zero_degree {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {d : ℕ} (hd : d = 0) :
    let z : ⋀[K]^d U :=
      LinearEquiv.ofEq (⋀[K]^0 U) (⋀[K]^d U) (congrArg (fun k ↦ ⋀[K]^k U) hd.symm)
        (exteriorPower.ιMulti K 0 Fin.elim0)
    exteriorPower.IsDecomposable z ∧ (z : ExteriorAlgebra K U) = 1 := by
  subst hd
  have hli : LinearIndependent K (Fin.elim0 : Fin 0 → U) := linearIndependent_empty_type
  refine ⟨exteriorPower.isDecomposable_ιMulti_of_linearIndependent hli, ?_⟩
  change ExteriorAlgebra.ιMulti K 0 Fin.elim0 = 1
  simp [ExteriorAlgebra.ιMulti_apply]

/-- Remark `\label{where}` (c) & Remark `\label{trivialcases}` (I), full MWCC: for any finite
field `K`, `1 ≤ ℓ ≤ m`, and consecutive `α : Fin ℓ ↪o Fin m`, `MWCCProp K V b α` holds. -/
theorem mwcc_of_isConsecutive {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (b : Module.Basis (Fin m) K V) {α : Fin ℓ ↪o Fin m}
    (hcons : IsConsecutive α) :
    MWCCProp K V b α := by
  intro P hP hcard
  let r := (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩ : ℕ) + 1
  have hℓr : ℓ ≤ r := by
    have h := Grassmannian.val_le_orderEmbedding_apply α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
    dsimp only at h
    omega
  let U := b.flag (α ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩).succ
  let bU := Grassmannian.truncatedFlagBasis b hℓ α
  let αU := Grassmannian.truncatedSchubertIndex hℓ α
  have hαU : αU = Grassmannian.topSchubertIndex hℓr :=
    truncatedSchubertIndex_eq_top_of_isConsecutive hℓ hcons
  rcases exists_truncated_hyperplane b hℓ α hP with ⟨P', hP_span, hP', hcardP⟩
  rw [hP_span, Grassmannian.isSchubertDecomposableHyperplane_truncated_iff b hℓ α P']
  have : FiniteDimensional K U := Module.Finite.of_basis bU
  have hfinU : Module.finrank K U = r := by rw [Module.finrank_eq_card_basis bU, Fintype.card_fin]
  have hsub_top : Grassmannian.schubertSubvariety bU αU = Set.univ := by
    rw [hαU, Grassmannian.schubertSubvariety_top bU hℓr]
  have hpl_top : Grassmannian.pluckerSchubertSubspace bU αU = ⊤ := by
    rw [hαU, pluckerSchubertSubspace_top_eq_top bU hℓr]
  have hblk_empty : Grassmannian.schubertBlockEnds αU = ∅ := by
    rw [hαU, schubertBlockEnds_top_eq_empty hℓr]
  have hdim_eq : Grassmannian.schubertDim αU = ℓ * (r - ℓ) := by
    rw [hαU, Grassmannian.schubertDim_topSchubertIndex hℓr]
  have hpℓU : (r - ℓ) + ℓ = Module.finrank K U := by rw [hfinU]; omega
  let volU : ⋀[K]^(Module.finrank K U) U ≃ₗ[K] K := (exists_volumeForm_setup bU).some
  rw [Grassmannian.isSchubertDecomposableHyperplane_iff_exists_wedgeHyperplane bU αU volU hpℓU P']
  refine ⟨hP', ?_⟩
  rcases eq_or_lt_of_le hℓr with hreq | hlt
  · have hsub0 : r - ℓ = 0 := by omega
    let z' : ⋀[K]^(r - ℓ) U :=
      LinearEquiv.ofEq (⋀[K]^0 U) (⋀[K]^(r - ℓ) U) (congrArg (fun d ↦ ⋀[K]^d U) hsub0.symm)
        (exteriorPower.ιMulti K 0 Fin.elim0)
    have hz0_spec := isDecomposable_zero_degree (K := K) (U := U) hsub0
    have hdec : exteriorPower.IsDecomposable z' := hz0_spec.1
    have hz_coe : (z' : ExteriorAlgebra K U) = 1 := hz0_spec.2
    have hfin_ext : Module.finrank K (⋀[K]^ℓ U) = 1 := by
      rw [Module.finrank_eq_card_basis (bU.exteriorPower ℓ), ← Nat.card_eq_fintype_card,
        Set.powersetCard.card, Nat.card_eq_fintype_card, Fintype.card_fin]
      change r.choose ℓ = 1
      rw [← hreq, Nat.choose_self]
    have hcov := (Grassmannian.isSchubertHyperplane_iff_covBy_submodule bU αU P').mp hP'
    rw [hpl_top] at hcov
    have hP'_bot : P'.submodule = ⊥ := by
      have hlt_sub :
          Module.finrank K P'.submodule < Module.finrank K (⊤ : Submodule K (⋀[K]^ℓ U)) :=
        Submodule.finrank_lt_finrank_of_lt hcov.1
      rw [finrank_top, hfin_ext] at hlt_sub
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hker_bot : LinearMap.ker (exteriorPower.wedge K U (r - ℓ) ℓ z') = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      have hcoe : (exteriorPower.wedge K U (r - ℓ) ℓ z' y : ExteriorAlgebra K U) =
          (y : ExteriorAlgebra K U) := by
        rw [exteriorPower.coe_wedge, hz_coe, one_mul]
      have hy0 : (y : ExteriorAlgebra K U) = 0 := by rw [← hcoe, hy, ZeroMemClass.coe_zero]
      exact Subtype.ext hy0
    refine ⟨z', (Grassmannian.isSchubertDecomposableElem_iff bU αU z').mpr
      ⟨hdec, fun i hi ↦ absurd (hblk_empty ▸ hi) (Finset.notMem_empty i)⟩, ?_⟩
    rw [Grassmannian.wedgeHyperplane_eq_ker_wedge, hker_bot, hpl_top, projectivization_top_eq_top,
      subspace_inf_top]
    apply Projectivization.Subspace.submodule.injective
    rw [hP'_bot, Projectivization.Subspace.submodule.apply_symm_apply]
  · rcases (Grassmannian.isSchubertHyperplane_iff_exists_wedgeHyperplane bU αU volU hpℓU P').mp hP'
      with ⟨z', ⟨L₀, _, hwa⟩, hP'eq⟩
    have hz0 : z' ≠ 0 := fun h0 ↦ hwa (h0 ▸ Grassmannian.wedgeAnnihilates_zero L₀)
    have heq : {L' : Grassmannian K ℓ U //
          L' ∈ Grassmannian.schubertSubvariety bU αU ∧ Grassmannian.pluckerEmbedding L' ∈ P'} ≃
        {L' : Grassmannian K ℓ U // Grassmannian.WedgeAnnihilates z' L'} :=
      Equiv.subtypeEquivRight fun L' ↦ by
        have hmem_univ : L' ∈ Grassmannian.schubertSubvariety bU αU := hsub_top ▸ Set.mem_univ L'
        rw [iff_true_intro hmem_univ, true_and, hP'eq, hpl_top, projectivization_top_eq_top,
          subspace_inf_top, Grassmannian.pluckerEmbedding_mem_wedgeHyperplane_iff]
    rw [hcardP, ← natCard_schubertSubvariety_truncated b hℓ α, ← schubertDim_truncated_eq hℓ α,
      Nat.card_congr heq, hsub_top, Nat.card_congr (Equiv.Set.univ _), hdim_eq] at hcard
    have hdec : exteriorPower.IsDecomposable z' :=
      (Grassmannian.card_wedgeAnnihilates_eq_iff_isDecomposable hℓ (hfinU ▸ hlt) hpℓU hz0).mp
        hcard
    exact ⟨z', (Grassmannian.isSchubertDecomposableElem_iff bU αU z').mpr
      ⟨hdec, fun i hi ↦ absurd (hblk_empty ▸ hi) (Finset.notMem_empty i)⟩, hP'eq⟩

/-- Remark `\label{remnotcontain}` (existence form over any field `K`): under the hypotheses of
`prop_case1`, for every `ν : Fin (m - ℓ) → K`, the Schubert hyperplane `P` does not contain the
`ν`-string fiber `s⁻¹(ν)`. -/
theorem exists_notMem_stringFiber_of_contains_stepPred {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P)
    (hcont : ∀ L' ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc),
      Grassmannian.pluckerEmbedding
        (Grassmannian.map (hyperplaneSubmodule b).subtype
          (hyperplaneSubmodule b).injective_subtype L') ∈ P)
    (ν : Fin (m - ℓ) → K) :
    ∃ L : schubertComplement b α hnc,
      stringProj b α hnc hlast L = ν ∧ Grassmannian.pluckerEmbedding L.1 ∉ P := by
  rcases exists_trunc_wedge_of_contains_stepPred b α hnc hlast hP hcont with
    ⟨z', _, hPc, hiff⟩
  rcases (Grassmannian.isSchubertHyperplane_iff_exists_dual_schubertSubvariety
    (truncBasis b) (schubertTrunc α) _).mp hPc with ⟨φ, ⟨Lc₀, hLc₀, hφLc₀⟩, hPc_eq⟩
  have hLc₀_not : Grassmannian.pluckerEmbedding Lc₀ ∉
      ((LinearMap.ker (exteriorPower.wedge K (hyperplaneSubmodule b) (m - ℓ) (ℓ - 1)
        z')).projectivization ⊓
        (Grassmannian.pluckerSchubertSubspace (truncBasis b) (schubertTrunc α)).projectivization) :=
    fun hmem ↦ by
      have h1 : Grassmannian.pluckerEmbedding Lc₀ ∈ Grassmannian.dualAnnihilatorHyperplane φ :=
        (hPc_eq ▸ hmem).1
      rw [Grassmannian.dualAnnihilatorHyperplane_def,
        Submodule.mem_projectivization_iff_submodule_le, Projectivization.submodule_eq,
        Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker] at h1
      exact hφLc₀ h1
  let L := (schubertComplementEquivProd b α hnc hlast).symm (ν, ⟨Lc₀, hLc₀⟩)
  have hL_proj : stringProj b α hnc hlast L = ν := by
    rw [← schubertComplementEquivProd_fst b α hnc hlast L, Equiv.apply_symm_apply]
  have hL_inter : intersectHyperplane b α hnc hlast L = ⟨Lc₀, hLc₀⟩ := by
    rw [← schubertComplementEquivProd_snd b α hnc hlast L, Equiv.apply_symm_apply]
  refine ⟨L, hL_proj, fun hmemP ↦ hLc₀_not ?_⟩
  have hmemPc := (hiff L).mp hmemP
  rwa [hL_inter] at hmemPc

/-- Remark `\label{remnotcontain}` (full form over finite fields): under the hypotheses of
`prop_case1`, for every `ν : Fin (m - ℓ) → K`, `P` does not contain the `ν`-string fiber `s⁻¹(ν)`
and meets it in strictly fewer than `|Ω_{\widecheck{α}}(b')|` points. -/
theorem not_subset_stringFiber_of_contains_stepPred {K V : Type*} [Field K] [Finite K]
    [AddCommGroup V] [Module K V] {ℓ m : ℕ} (b : Module.Basis (Fin m) K V) (α : Fin ℓ ↪o Fin m)
    (hnc : ¬ IsConsecutive α)
    (hlast : (α ⟨ℓ - 1, Nat.sub_lt (Nat.lt_trans Nat.zero_lt_one
      (two_le_of_not_isConsecutive hnc)) Nat.one_pos⟩ : ℕ) = m - 1)
    {P : Projectivization.Subspace K (⋀[K]^ℓ V)}
    (hP : Grassmannian.IsSchubertHyperplane b α P)
    (hcont : ∀ L' ∈ Grassmannian.schubertSubvariety (truncBasis b) (schubertStepPred α hnc),
      Grassmannian.pluckerEmbedding
        (Grassmannian.map (hyperplaneSubmodule b).subtype
          (hyperplaneSubmodule b).injective_subtype L') ∈ P)
    (ν : Fin (m - ℓ) → K) :
    (∃ L : schubertComplement b α hnc,
        stringProj b α hnc hlast L = ν ∧ Grassmannian.pluckerEmbedding L.1 ∉ P) ∧
      Nat.card {L : schubertComplement b α hnc //
          stringProj b α hnc hlast L = ν ∧ Grassmannian.pluckerEmbedding L.1 ∈ P} <
        Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) := by
  classical
  have : Finite V := Finite.of_equiv (Fin m → K) b.equivFun.symm.toEquiv
  have : Finite (Submodule K V) := Finite.of_injective SetLike.coe SetLike.coe_injective
  have : Finite (Grassmannian K ℓ V) :=
    Finite.of_injective Grassmannian.submodule (fun _ _ h ↦ Grassmannian.ext h)
  rcases exists_notMem_stringFiber_of_contains_stepPred b α hnc hlast hP hcont ν with
    ⟨L₀, hL₀ν, hL₀P⟩
  refine ⟨⟨L₀, hL₀ν, hL₀P⟩, ?_⟩
  have hcard_fib :
      Nat.card {L : schubertComplement b α hnc // stringProj b α hnc hlast L = ν} =
        Nat.card (Grassmannian.schubertSubvariety (truncBasis b) (schubertTrunc α)) :=
    Nat.card_congr (stringFiberEquiv b α hnc hlast ν).symm
  rw [← hcard_fib]
  let f : {L : schubertComplement b α hnc //
      stringProj b α hnc hlast L = ν ∧ Grassmannian.pluckerEmbedding L.1 ∈ P} →
      {L : schubertComplement b α hnc // stringProj b α hnc hlast L = ν} :=
    fun L ↦ ⟨L.1, L.2.1⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  let _inst1 := Fintype.ofFinite {L : schubertComplement b α hnc // stringProj b α hnc hlast L = ν}
  let _inst2 := Fintype.ofFinite {L : schubertComplement b α hnc //
    stringProj b α hnc hlast L = ν ∧ Grassmannian.pluckerEmbedding L.1 ∈ P}
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hf (b := ⟨L₀, hL₀ν⟩) fun ⟨L, hL⟩ ↦
    hL₀P ((congr_arg (fun x : {L : schubertComplement b α hnc //
      stringProj b α hnc hlast L = ν} ↦ Grassmannian.pluckerEmbedding x.1.1 ∈ P) hL) ▸ L.2.2)

end Section3Setup

end Papers.arxiv_2603_14247
