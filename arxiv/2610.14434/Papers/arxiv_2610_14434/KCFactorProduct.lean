module

/- Source paper attribution (adapted work):
   Authors: Xiaoquan Xu, Wei Ji.
   Title: "Products of co-sober spaces need not be co-sober", arXiv:2610.14434v1,
   https://arxiv.org/abs/2610.14434v1.
   Copyright (c) 2026 Xiaoquan Xu, Wei Ji; retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per
   Section 5 of CC BY 4.0).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import PaperLib.Topology.DomainTopology.CoSober

/-!
# Products of Co-Sober Spaces with a $\mathrm{KC}$ Factor

Although binary products (and even squares) of co-sober spaces need not be co-sober in general,
co-sobriety is preserved by binary products whenever one factor is a $\mathrm{KC}$-space (every
compact subset is closed). This module formalizes Section 7 of Xu and Ji (`arXiv:2610.14434v1`),
establishing product formulas for singleton saturations, preservation of compact saturated sets
under coordinate projections and $T_1$ singleton slices, stability of $k$-irreducibility under
projection onto a $\mathrm{KC}$ factor, closure of co-sober spaces under binary products with a
$\mathrm{KC}$ factor (and hence with a Fréchet–Urysohn $\mathrm{US}$ factor or a first-countable
$\mathrm{US}$ factor), and concrete non-Hausdorff product witnesses on
`ℝ × CofiniteTopology ℕ` and `ℝ × Prop`.

## Main declarations

- `TopologicalSpace.nhdsKer_singleton_prod`,
  `TopologicalSpace.nhdsKer_singleton_prod_of_t1Space_left`,
  `TopologicalSpace.nhdsKer_singleton_prod_of_t1Space_right`: product formulas for point
  saturations $\uparrow(x, y) = \uparrow x \times \uparrow y$, simplifying to $\{x\} \times
  \uparrow y$ (respectively $\uparrow x \times \{y\}$) when the corresponding factor is $T_1$.
- `TopologicalSpace.IsCompactSaturated.image_fst`,
  `TopologicalSpace.IsCompactSaturated.image_snd`: coordinate projections map compact saturated
  subsets of $X \times Y$ to compact saturated subsets of $X$ and $Y$.
- `TopologicalSpace.IsCompactSaturated.singleton_prod`,
  `TopologicalSpace.IsCompactSaturated.prod_singleton`,
  `TopologicalSpace.isCompactSaturated_singleton_prod_iff`,
  `TopologicalSpace.isKIrreducible_singleton_prod_iff`: compact saturation and $k$-irreducibility
  for singleton slices $\{x\} \times L$ when $X$ is $T_1$ (and symmetrically $K \times \{y\}$ when
  $Y$ is $T_1$).
- `TopologicalSpace.IsKIrreducible.image_fst_of_kcSpace`: when $X$ is a $\mathrm{KC}$-space, the
  first projection $\pi_X(K)$ of any $k$-irreducible subset $K \subseteq X \times Y$ is
  $k$-irreducible in $X$.
- `TopologicalSpace.CoSoberSpace.prod_of_kcSpace_left`,
  `TopologicalSpace.CoSoberSpace.prod_of_kcSpace_right`: the product $X \times Y$ of two co-sober
  spaces is co-sober whenever $X$ or $Y$ is a $\mathrm{KC}$-space.
- `TopologicalSpace.CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_left`,
  `TopologicalSpace.CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_right`: the product of two
  co-sober spaces is co-sober whenever one factor is a Fréchet–Urysohn $\mathrm{US}$-space.
- `TopologicalSpace.CoSoberSpace.prod_of_firstCountableTopology_usSpace_left`,
  `TopologicalSpace.CoSoberSpace.prod_of_firstCountableTopology_usSpace_right`: the product of two
  co-sober spaces is co-sober whenever one factor is a first-countable $\mathrm{US}$-space.
- `TopologicalSpace.coSoberSpace_real_prod_cofinite_nat`,
  `TopologicalSpace.coSoberSpace_cofinite_nat_prod_real`,
  `TopologicalSpace.not_kcSpace_real_prod_cofinite_nat`,
  `TopologicalSpace.not_t2Space_real_prod_cofinite_nat`,
  `TopologicalSpace.coSoberSpace_real_prod_prop`,
  `TopologicalSpace.not_t1Space_real_prod_prop`: intended-domain non-vacuity witnesses
  exhibiting co-sober products that fail to be $\mathrm{KC}$, Hausdorff, or $T_1$.

## Source correspondence

Cites `Products_of_co-sober_spaces_need_not_be_co-sober.tex`
(`arXiv:2610.14434v1`, Section 7, `\label{sec:kc}`):

- `\label{prop:kc}`: `nhdsKer_singleton_prod`, `nhdsKer_singleton_prod_of_t1Space_left`,
  `nhdsKer_singleton_prod_of_t1Space_right`, `IsCompactSaturated.image_fst`,
  `IsCompactSaturated.image_snd`, `IsCompactSaturated.singleton_prod`,
  `IsCompactSaturated.prod_singleton`, `isCompactSaturated_singleton_prod_iff`,
  `isKIrreducible_singleton_prod_iff`, `IsKIrreducible.image_fst_of_kcSpace`,
  `CoSoberSpace.prod_of_kcSpace_left`, `CoSoberSpace.prod_of_kcSpace_right`.
- `\label{cor:frechet}`: `CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_left`,
  `CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_right`.
- `\label{cor:c1}`: `CoSoberSpace.prod_of_firstCountableTopology_usSpace_left`,
  `CoSoberSpace.prod_of_firstCountableTopology_usSpace_right`,
  `coSoberSpace_real_prod_cofinite_nat`, `coSoberSpace_cofinite_nat_prod_real`,
  `not_kcSpace_real_prod_cofinite_nat`, `not_t2Space_real_prod_cofinite_nat`,
  `coSoberSpace_real_prod_prop`, `not_t1Space_real_prod_prop`.
-/

public section

open Set Topology TopologicalSpace

universe u v

namespace Papers.«arxiv_2610_14434»

namespace TopologicalSpace

/-! ### 1. Specialization, Saturation, Projections, and Slices in Products -/

private lemma eq_singleton_prod_image_snd_of_subset {X : Type u} {Y : Type v}
    {x : X} {L : Set Y} {M : Set (X × Y)} (hM : M ⊆ ({x} : Set X) ×ˢ L) :
    M = ({x} : Set X) ×ˢ (Prod.snd '' M) := by
  ext ⟨x', y'⟩
  refine ⟨fun hmem ↦ ⟨(hM hmem).1, ⟨(x', y'), hmem, rfl⟩⟩, ?_⟩
  rintro ⟨hx', ⟨x₀, y₀⟩, hmem, rfl⟩
  have hx₀ : x₀ = x := mem_singleton_iff.mp (hM hmem).1
  have hx'eq : x' = x₀ := (mem_singleton_iff.mp hx').trans hx₀.symm
  exact hx'eq ▸ hmem

section ProductSaturation

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a binary product $X \times Y$, the upward saturation `nhdsKer {(x, y)}` of a point $(x, y)$
is the Cartesian product `nhdsKer {x} ×ˢ nhdsKer {y}` of the coordinate saturations. -/
theorem nhdsKer_singleton_prod (x : X) (y : Y) :
    nhdsKer ({(x, y)} : Set (X × Y)) = nhdsKer {x} ×ˢ nhdsKer {y} := by
  ext ⟨x', y'⟩
  simp only [mem_nhdsKer_singleton, specializes_prod, mem_prod]

/-- When $X$ is a $T_1$ space, the upward saturation `nhdsKer {(x, y)}` in $X \times Y$ equals the
singleton slice `{x} ×ˢ nhdsKer {y}`. -/
theorem nhdsKer_singleton_prod_of_t1Space_left [T1Space X] (x : X) (y : Y) :
    nhdsKer ({(x, y)} : Set (X × Y)) = ({x} : Set X) ×ˢ nhdsKer {y} := by
  ext ⟨x', y'⟩
  simp only [mem_nhdsKer_singleton, specializes_prod, specializes_iff_eq, mem_prod,
    mem_singleton_iff]

/-- When $Y$ is a $T_1$ space, the upward saturation `nhdsKer {(x, y)}` in $X \times Y$ equals the
singleton slice `nhdsKer {x} ×ˢ {y}`. -/
theorem nhdsKer_singleton_prod_of_t1Space_right [T1Space Y] (x : X) (y : Y) :
    nhdsKer ({(x, y)} : Set (X × Y)) = nhdsKer {x} ×ˢ ({y} : Set Y) := by
  ext ⟨x', y'⟩
  simp only [mem_nhdsKer_singleton, specializes_prod, specializes_iff_eq, mem_prod,
    mem_singleton_iff]

/-- The first coordinate projection `Prod.fst '' K` of a compact saturated subset $K \subseteq
X \times Y$ is compact saturated in $X$. -/
theorem IsCompactSaturated.image_fst {K : Set (X × Y)} (hK : IsCompactSaturated K) :
    IsCompactSaturated (Prod.fst '' K) := by
  refine isCompactSaturated_iff.mpr ⟨hK.isCompact.image continuous_fst, ?_⟩
  intro x x' hxx' hx
  obtain ⟨⟨x₀, y⟩, hxyK, rfl⟩ := hx
  have hspec : (x', y) ⤳ (x₀, y) := hxx'.prod (specializes_refl y)
  exact ⟨(x', y), hK.stableUnderGeneralization hspec hxyK, rfl⟩

/-- The second coordinate projection `Prod.snd '' K` of a compact saturated subset $K \subseteq
X \times Y$ is compact saturated in $Y$. -/
theorem IsCompactSaturated.image_snd {K : Set (X × Y)} (hK : IsCompactSaturated K) :
    IsCompactSaturated (Prod.snd '' K) := by
  refine isCompactSaturated_iff.mpr ⟨hK.isCompact.image continuous_snd, ?_⟩
  intro y y' hyy' hy
  obtain ⟨⟨x, y₀⟩, hxyK, rfl⟩ := hy
  have hspec : (x, y') ⤳ (x, y₀) := (specializes_refl x).prod hyy'
  exact ⟨(x, y'), hK.stableUnderGeneralization hspec hxyK, rfl⟩

/-- If $X$ is $T_1$ and $L \subseteq Y$ is compact saturated, then the slice `{x} ×ˢ L` is compact
saturated in $X \times Y$. -/
theorem IsCompactSaturated.singleton_prod [T1Space X] (x : X) {L : Set Y}
    (hL : IsCompactSaturated L) :
    IsCompactSaturated (({x} : Set X) ×ˢ L) := by
  refine isCompactSaturated_iff.mpr ⟨isCompact_singleton.prod hL.isCompact, ?_⟩
  rintro ⟨x₀, y₀⟩ ⟨x', y'⟩ hspec ⟨hx₀, hy₀⟩
  rw [specializes_prod] at hspec
  have hx' : x' = x := hspec.1.eq.trans (mem_singleton_iff.mp hx₀)
  exact ⟨mem_singleton_iff.mpr hx', hL.stableUnderGeneralization hspec.2 hy₀⟩

/-- If $Y$ is $T_1$ and $K \subseteq X$ is compact saturated, then the slice `K ×ˢ {y}` is compact
saturated in $X \times Y$. -/
theorem IsCompactSaturated.prod_singleton [T1Space Y] {K : Set X}
    (hK : IsCompactSaturated K) (y : Y) :
    IsCompactSaturated (K ×ˢ ({y} : Set Y)) := by
  refine isCompactSaturated_iff.mpr ⟨hK.isCompact.prod isCompact_singleton, ?_⟩
  rintro ⟨x₀, y₀⟩ ⟨x', y'⟩ hspec ⟨hx₀, hy₀⟩
  rw [specializes_prod] at hspec
  have hy' : y' = y := hspec.2.eq.trans (mem_singleton_iff.mp hy₀)
  exact ⟨hK.stableUnderGeneralization hspec.1 hx₀, mem_singleton_iff.mpr hy'⟩

/-- When $X$ is $T_1$, a singleton slice `{x} ×ˢ L` is compact saturated in $X \times Y$ if and
only if $L$ is compact saturated in $Y$. -/
@[grind =]
theorem isCompactSaturated_singleton_prod_iff [T1Space X] (x : X) {L : Set Y} :
    IsCompactSaturated (({x} : Set X) ×ˢ L) ↔ IsCompactSaturated L := by
  refine ⟨fun h ↦ ?_, fun hL ↦ IsCompactSaturated.singleton_prod x hL⟩
  simpa only [snd_image_prod (singleton_nonempty x) L] using IsCompactSaturated.image_snd h

/-- When $X$ is $T_1$, a singleton slice `{x} ×ˢ L` is $k$-irreducible in $X \times Y$ if and only
if $L$ is $k$-irreducible in $Y$. -/
@[grind =]
theorem isKIrreducible_singleton_prod_iff [T1Space X] (x : X) {L : Set Y} :
    IsKIrreducible (({x} : Set X) ×ˢ L) ↔ IsKIrreducible L := by
  refine ⟨fun hK ↦ ?_, fun hL ↦ ?_⟩
  · have hLc : IsCompactSaturated L :=
      (isCompactSaturated_singleton_prod_iff x).mp hK.isCompactSaturated
    have hLne : L.Nonempty := by
      simpa only [snd_image_prod (singleton_nonempty x) L] using hK.nonempty.image Prod.snd
    refine (isKIrreducible_iff_of_isCompactSaturated hLc).mpr ⟨hLne, fun L₁ L₂ hL₁ hL₂ heq ↦ ?_⟩
    have hsplit : ({x} : Set X) ×ˢ L = ({x} : Set X) ×ˢ L₁ ∪ ({x} : Set X) ×ˢ L₂ := by
      rw [heq, prod_union]
    rcases hK.eq_or_eq (IsCompactSaturated.singleton_prod x hL₁)
        (IsCompactSaturated.singleton_prod x hL₂) hsplit with h₁ | h₂
    · left
      simpa only [snd_image_prod (singleton_nonempty x)] using congrArg (Prod.snd '' ·) h₁
    · right
      simpa only [snd_image_prod (singleton_nonempty x)] using congrArg (Prod.snd '' ·) h₂
  · have hKc : IsCompactSaturated (({x} : Set X) ×ˢ L) :=
      IsCompactSaturated.singleton_prod x hL.isCompactSaturated
    refine (isKIrreducible_iff_of_isCompactSaturated hKc).mpr
      ⟨(singleton_nonempty x).prod hL.nonempty, fun K₁ K₂ hK₁ hK₂ heq ↦ ?_⟩
    have hsub₁ : K₁ ⊆ ({x} : Set X) ×ˢ L := subset_union_left.trans heq.symm.subset
    have hsub₂ : K₂ ⊆ ({x} : Set X) ×ˢ L := subset_union_right.trans heq.symm.subset
    have hK₁eq : K₁ = ({x} : Set X) ×ˢ (Prod.snd '' K₁) :=
      eq_singleton_prod_image_snd_of_subset hsub₁
    have hK₂eq : K₂ = ({x} : Set X) ×ˢ (Prod.snd '' K₂) :=
      eq_singleton_prod_image_snd_of_subset hsub₂
    have hLsplit : L = Prod.snd '' K₁ ∪ Prod.snd '' K₂ := by
      simpa only [snd_image_prod (singleton_nonempty x) L, image_union] using
        congrArg (Prod.snd '' ·) heq
    rcases hL.eq_or_eq (IsCompactSaturated.image_snd hK₁)
        (IsCompactSaturated.image_snd hK₂) hLsplit with h₁ | h₂
    · exact Or.inl (by rw [hK₁eq, ← h₁])
    · exact Or.inr (by rw [hK₂eq, ← h₂])

end ProductSaturation

/-! ### 2. Products with a $\mathrm{KC}$ or $\mathrm{US}$ Factor -/

section KCFactorProducts

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

private lemma mem_nonemptyCompactSaturateds_inter_prod_univ [KCSpace X] {K : Set (X × Y)}
    (hK : IsCompactSaturated K) {B : Set X} (hB : B ∈ nonemptyCompactSaturateds X)
    (hBK : B ⊆ Prod.fst '' K) :
    K ∩ (B ×ˢ (univ : Set Y)) ∈ nonemptyCompactSaturateds (X × Y) := by
  obtain ⟨⟨x₀, hx₀B⟩, hBcs⟩ := mem_nonemptyCompactSaturateds_iff.mp hB
  obtain ⟨⟨x₁, y₁⟩, hxyK, rfl⟩ := hBK hx₀B
  have hcl : IsClosed (B ×ˢ (univ : Set Y)) :=
    (KCSpace.isClosed_of_isCompact hBcs.isCompact).prod isClosed_univ
  have hcomp : IsCompact (K ∩ (B ×ˢ (univ : Set Y))) := hK.isCompact.inter_right hcl
  have hsat : StableUnderGeneralization (K ∩ (B ×ˢ (univ : Set Y))) := by
    rintro p' p hspec ⟨hpK, hpB, -⟩
    exact ⟨hK.stableUnderGeneralization hspec hpK,
      hBcs.stableUnderGeneralization hspec.fst hpB, mem_univ _⟩
  exact mem_nonemptyCompactSaturateds_iff.mpr
    ⟨⟨(x₁, y₁), hxyK, hx₀B, mem_univ _⟩, isCompactSaturated_iff.mpr ⟨hcomp, hsat⟩⟩

/-- When $X$ is a $\mathrm{KC}$-space, the first coordinate projection `Prod.fst '' K` of every
$k$-irreducible subset $K \subseteq X \times Y$ is $k$-irreducible in $X$. -/
theorem IsKIrreducible.image_fst_of_kcSpace [KCSpace X] {K : Set (X × Y)}
    (hK : IsKIrreducible K) :
    IsKIrreducible (Prod.fst '' K) := by
  refine isKIrreducible_iff.mpr
    ⟨mem_nonemptyCompactSaturateds_iff.mpr
      ⟨hK.nonempty.image Prod.fst, IsCompactSaturated.image_fst hK.isCompactSaturated⟩, ?_⟩
  intro A₁ A₂ hA₁ hA₂ heq
  have hsub₁ : A₁ ⊆ Prod.fst '' K := subset_union_left.trans heq.symm.subset
  have hsub₂ : A₂ ⊆ Prod.fst '' K := subset_union_right.trans heq.symm.subset
  let K₁ : Set (X × Y) := K ∩ (A₁ ×ˢ univ)
  let K₂ : Set (X × Y) := K ∩ (A₂ ×ˢ univ)
  have hK₁ : K₁ ∈ nonemptyCompactSaturateds (X × Y) :=
    mem_nonemptyCompactSaturateds_inter_prod_univ hK.isCompactSaturated hA₁ hsub₁
  have hK₂ : K₂ ∈ nonemptyCompactSaturateds (X × Y) :=
    mem_nonemptyCompactSaturateds_inter_prod_univ hK.isCompactSaturated hA₂ hsub₂
  have hKunion : K = K₁ ∪ K₂ := by
    refine Subset.antisymm (fun p hp ↦ ?_)
      (union_subset inter_subset_left inter_subset_left)
    have hpA : p.1 ∈ A₁ ∪ A₂ := heq ▸ mem_image_of_mem Prod.fst hp
    rcases hpA with hp₁ | hp₂
    · exact Or.inl ⟨hp, hp₁, mem_univ _⟩
    · exact Or.inr ⟨hp, hp₂, mem_univ _⟩
  rcases (isKIrreducible_iff.mp hK).2 hK₁ hK₂ hKunion with h₁ | h₂
  · left
    refine Subset.antisymm (fun x hx ↦ ?_) hsub₁
    rcases hx with ⟨p, hpK, rfl⟩
    exact ((h₁ ▸ hpK : p ∈ K₁)).2.1
  · right
    refine Subset.antisymm (fun x hx ↦ ?_) hsub₂
    rcases hx with ⟨p, hpK, rfl⟩
    exact ((h₂ ▸ hpK : p ∈ K₂)).2.1

/-- If $X$ and $Y$ are co-sober spaces and $X$ is a $\mathrm{KC}$-space, then the binary product
$X \times Y$ is co-sober. -/
theorem CoSoberSpace.prod_of_kcSpace_left [CoSoberSpace X] [CoSoberSpace Y] [KCSpace X] :
    CoSoberSpace (X × Y) := by
  refine (coSoberSpace_iff (X × Y)).mpr ⟨inferInstance, fun K hK ↦ ?_⟩
  have hA : IsKIrreducible (Prod.fst '' K) := IsKIrreducible.image_fst_of_kcSpace hK
  obtain ⟨x, hx⟩ :=
    (coSoberSpace_iff_forall_isKIrreducible_eq_singleton.mp ‹CoSoberSpace X›) hA
  let L : Set Y := Prod.snd '' K
  have hKeq : K = ({x} : Set X) ×ˢ L := by
    ext ⟨x', y'⟩
    refine ⟨fun hmem ↦ ?_, ?_⟩
    · have hx' : x' ∈ ({x} : Set X) := hx ▸ mem_image_of_mem Prod.fst hmem
      exact ⟨hx', ⟨(x', y'), hmem, rfl⟩⟩
    · rintro ⟨hx', ⟨x₀, y₀⟩, hmem, rfl⟩
      have hx₀ : x₀ = x := mem_singleton_iff.mp (hx ▸ mem_image_of_mem Prod.fst hmem)
      have hx'eq : x' = x₀ := (mem_singleton_iff.mp hx').trans hx₀.symm
      exact hx'eq ▸ hmem
  have hL : IsKIrreducible L :=
    (isKIrreducible_singleton_prod_iff x).mp (hKeq ▸ hK)
  obtain ⟨y, hy⟩ := _root_.TopologicalSpace.CoSoberSpace.exists_eq_nhdsKer_singleton hL
  refine ⟨(x, y), ?_⟩
  rw [hKeq, hy, ← nhdsKer_singleton_prod_of_t1Space_left x y]

/-- If $X$ and $Y$ are co-sober spaces and $Y$ is a $\mathrm{KC}$-space, then the binary product
$X \times Y$ is co-sober. -/
theorem CoSoberSpace.prod_of_kcSpace_right [CoSoberSpace X] [CoSoberSpace Y] [KCSpace Y] :
    CoSoberSpace (X × Y) := by
  have : CoSoberSpace (Y × X) := CoSoberSpace.prod_of_kcSpace_left
  exact (Homeomorph.prodComm Y X).coSoberSpace

/-- If $X$ and $Y$ are co-sober spaces and $X$ is a Fréchet–Urysohn $\mathrm{US}$-space, then the
binary product $X \times Y$ is co-sober. -/
theorem CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_left [CoSoberSpace X] [CoSoberSpace Y]
    [FrechetUrysohnSpace X] [USSpace X] :
    CoSoberSpace (X × Y) := by
  have : KCSpace X := KCSpace.of_frechetUrysohnSpace_usSpace
  exact CoSoberSpace.prod_of_kcSpace_left

/-- If $X$ and $Y$ are co-sober spaces and $Y$ is a Fréchet–Urysohn $\mathrm{US}$-space, then the
binary product $X \times Y$ is co-sober. -/
theorem CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_right [CoSoberSpace X] [CoSoberSpace Y]
    [FrechetUrysohnSpace Y] [USSpace Y] :
    CoSoberSpace (X × Y) := by
  have : KCSpace Y := KCSpace.of_frechetUrysohnSpace_usSpace
  exact CoSoberSpace.prod_of_kcSpace_right

/-- If $X$ and $Y$ are co-sober spaces and $X$ is a first-countable $\mathrm{US}$-space, then the
binary product $X \times Y$ is co-sober. -/
theorem CoSoberSpace.prod_of_firstCountableTopology_usSpace_left [CoSoberSpace X] [CoSoberSpace Y]
    [FirstCountableTopology X] [USSpace X] :
    CoSoberSpace (X × Y) :=
  CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_left

/-- If $X$ and $Y$ are co-sober spaces and $Y$ is a first-countable $\mathrm{US}$-space, then the
binary product $X \times Y$ is co-sober. -/
theorem CoSoberSpace.prod_of_firstCountableTopology_usSpace_right [CoSoberSpace X] [CoSoberSpace Y]
    [FirstCountableTopology Y] [USSpace Y] :
    CoSoberSpace (X × Y) :=
  CoSoberSpace.prod_of_frechetUrysohnSpace_usSpace_right

end KCFactorProducts

/-! ### 3. Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-Hausdorff co-sober product: `ℝ × CofiniteTopology ℕ` is co-sober because `ℝ` is a
first-countable $\mathrm{US}$ (and $\mathrm{KC}$) co-sober space and `CofiniteTopology ℕ` is
co-sober (even though `CofiniteTopology ℕ` is neither $\mathrm{KC}$ nor $\mathrm{US}$). -/
theorem coSoberSpace_real_prod_cofinite_nat : CoSoberSpace (ℝ × CofiniteTopology ℕ) := by
  have : CoSoberSpace (CofiniteTopology ℕ) := coSoberSpace_cofinite_nat
  exact CoSoberSpace.prod_of_firstCountableTopology_usSpace_left

/-- Symmetric concrete non-Hausdorff co-sober product: `CofiniteTopology ℕ × ℝ` is co-sober. -/
theorem coSoberSpace_cofinite_nat_prod_real : CoSoberSpace (CofiniteTopology ℕ × ℝ) := by
  have : CoSoberSpace (CofiniteTopology ℕ) := coSoberSpace_cofinite_nat
  exact CoSoberSpace.prod_of_firstCountableTopology_usSpace_right

/-- `ℝ × CofiniteTopology ℕ` is not a $\mathrm{KC}$-space, demonstrating that the co-sober product
obtained from `CoSoberSpace.prod_of_kcSpace_left` lies strictly outside the $\mathrm{KC}$ class. -/
theorem not_kcSpace_real_prod_cofinite_nat : ¬ KCSpace (ℝ × CofiniteTopology ℕ) := by
  intro hKC
  refine not_kcSpace_cofinite_nat ((kcSpace_iff (CofiniteTopology ℕ)).mpr fun K hK ↦ ?_)
  have hcl : IsClosed (({(0 : ℝ)} : Set ℝ) ×ˢ K) :=
    hKC.isClosed_of_isCompact (isCompact_singleton.prod hK)
  have hpre : (fun y : CofiniteTopology ℕ ↦ ((0 : ℝ), y)) ⁻¹' (({(0 : ℝ)} : Set ℝ) ×ˢ K) = K := by
    ext y
    simp
  rw [← hpre]
  exact hcl.preimage (Continuous.prodMk_right (0 : ℝ))

/-- `ℝ × CofiniteTopology ℕ` is not Hausdorff ($T_2$), confirming that its co-sobriety is not an
instance of `CoSoberSpace.of_t2Space`. -/
theorem not_t2Space_real_prod_cofinite_nat : ¬ T2Space (ℝ × CofiniteTopology ℕ) :=
  fun hT2 ↦ not_kcSpace_real_prod_cofinite_nat (@instKCSpaceOfT2Space _ _ hT2)

/-- Concrete non-$T_1$ co-sober product: `ℝ × Prop` (the product of `ℝ` with the Sierpiński space
`Prop`) is co-sober. -/
theorem coSoberSpace_real_prod_prop : CoSoberSpace (ℝ × Prop) := by
  have : T0Space Prop := t0Space_prop
  exact CoSoberSpace.prod_of_kcSpace_left

/-- `ℝ × Prop` is not $T_1$, witnessing `CoSoberSpace.prod_of_kcSpace_left` when the second factor
has nontrivial specialization order (`True ⤳ False`). -/
theorem not_t1Space_real_prod_prop : ¬ T1Space (ℝ × Prop) := by
  intro hT1
  have htop : (True : Prop) ⤳ False :=
    specializes_iff_nhds.mpr (by simp)
  have hprod : ((0 : ℝ), True) ⤳ ((0 : ℝ), False) :=
    (specializes_refl (0 : ℝ)).prod htop
  have heq : True = False := congrArg Prod.snd hprod.eq
  exact heq ▸ trivial

end NonVacuityWitnesses

end TopologicalSpace

end Papers.«arxiv_2610_14434»
