module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Miller, "Two Generalizations of the G_0
   Dichotomy", arXiv:2610.25587, https://arxiv.org/abs/2610.25587. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.KappaSouslin
public import Papers.arxiv_2610_25587.TraceProperties
public import Papers.arxiv_2610_25587.UniformAnalytic

import PaperLib.SetTheory.Descriptive.QuasiBorel
import Papers.arxiv_2610_25587.UniformDichotomy
import TauCeti.SetTheory.Descriptive.BorelColoring
import TauCeti.SetTheory.Descriptive.GSGraph
import TauCeti.Topology.Instances.CantorSpace

/-!
# The $\kappa$-Souslin $\mathbb{G}_0$ Dichotomy

This module formalizes Kanovei's $\kappa$-Souslin $\mathbb{G}_0$ dichotomy
(`kappaSouslin_gZero_dichotomy`) from the Introduction and Section 4 of B. Miller, *"Two
Generalizations of the $\mathbb{G}_0$ Dichotomy"* (`arXiv:2610.25587`), proved under standard Lean
axioms by combining the uniform $\mathbb{G}_0$ dichotomy (`uniform_gZero_dichotomy`) with the
Baire-category trace and stratification machinery of `TraceProperties`:

1. **Stratification bridges (`isParameterPreserving_stratificationMap`,
   `IsStratification.hasUniformlyAnalyticSections`, `IsStratification.snd_mem`)**:
   Every stratification $A' \subseteq (\mathbb{N} \to K) \times X$ of a $K$-Souslin set
   $A \subseteq X$ over a discrete alphabet $K$ has uniformly analytic sections and projects into
   $A$ on its second coordinate.
2. **The $\kappa$-Souslin $\mathbb{G}_0$ dichotomy (`kappaSouslin_gZero_dichotomy`)**:
   For an infinite cardinal $\kappa$, a Hausdorff space $X$, and any $\kappa$-Souslin relation
   $G \subseteq X \times X$ (generalizing the digraph hypothesis since irreflexivity is not needed
   in either branch), either $G$ admits a $\kappa^+$-Borel coloring
   $c \colon X \to D_\kappa$, or there exists a continuous homomorphism
   $\pi \colon (\mathbb{N} \to \mathrm{Bool}) \to X$ from $\mathbb{G}_0$ to $G$.
3. **Intended-domain non-vacuity and sharpness (`kappaSouslin_gZero_dichotomy_witnesses`,
   `kappaSouslin_gZero_dichotomy_both_at_continuum`)**:
   Explicit non-degenerate uncountable $\aleph_1$-Souslin digraphs (which fail to be
   $\mathbb{N}$-Souslin) realizing each branch exclusively at $\kappa = \aleph_1$, together with a
   sharpness witness at $\kappa = 2^{\aleph_0}$ on $\mathbb{G}_0$ showing that both branches of the
   inclusive disjunction can hold simultaneously.

## Main declarations

- `Papers.arxiv_2610_25587.isParameterPreserving_stratificationMap`,
  `Papers.arxiv_2610_25587.IsStratification.hasUniformlyAnalyticSections`,
  `Papers.arxiv_2610_25587.IsStratification.snd_mem`.
- `Papers.arxiv_2610_25587.kappaSouslin_gZero_dichotomy`.
- `Papers.arxiv_2610_25587.kappaSouslin_gZero_dichotomy_witnesses`,
  `Papers.arxiv_2610_25587.kappaSouslin_gZero_dichotomy_both_at_continuum`.

## Source correspondence

- `uniformgzero.tex` (`arXiv:2610.25587`):
  - Section 4 stratification properties: `isParameterPreserving_stratificationMap`,
    `IsStratification.hasUniformlyAnalyticSections`, `IsStratification.snd_mem`.
  - `\label{introtheorem:kanovei}` (and Section 4 proof): `kappaSouslin_gZero_dichotomy`.

## Formalization Notes

None.
-/

public section

open Cardinal Function Set TopologicalSpace Topology

namespace Papers.arxiv_2610_25587

universe u v

/-! ### Stratification Bridges to Uniformly Analytic Sections -/

section StratificationBridges

/-- For any subset `C ⊆ ℕ → K` and map `φ : C → X`, `stratificationMap C φ` is parameter
preserving. -/
theorem isParameterPreserving_stratificationMap {K X : Type*} (C : Set (ℕ → K)) (φ : C → X) :
    IsParameterPreserving (stratificationMap C φ) :=
  fun _ ↦ rfl

/-- Every stratification `A' ⊆ (ℕ → K) × X` of a `K`-Souslin set `A ⊆ X` over a discrete
topological space `K` has uniformly analytic sections. -/
theorem IsStratification.hasUniformlyAnalyticSections
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K] [TopologicalSpace X]
    {A : Set X} {A' : Set ((ℕ → K) × X)} (hA' : IsStratification K A A') :
    HasUniformlyAnalyticSections A' := by
  obtain ⟨C, hC, φ, hφ, _, rfl⟩ := (isStratification_iff K).mp hA'
  exact hasUniformlyAnalyticSections_iff.mpr
    ⟨stratificationSet C, isClosed_stratificationSet hC, stratificationMap C φ,
      continuous_stratificationMap hφ, isParameterPreserving_stratificationMap C φ, rfl⟩

/-- Every pair `(σ, x)` belonging to a stratification `A'` of `A` satisfies `x ∈ A`. -/
theorem IsStratification.snd_mem
    {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    {A : Set X} {A' : Set ((ℕ → K) × X)} (hA' : IsStratification K A A')
    {σ : ℕ → K} {x : X} (hx : (σ, x) ∈ A') : x ∈ A := by
  obtain ⟨C, _, φ, _, rfl, rfl⟩ := (isStratification_iff K).mp hA'
  obtain ⟨p, hp⟩ := hx
  rw [stratificationMap_apply] at hp
  have hsnd : φ ⟨p.1.1 ∘ p.1.2, p.2⟩ = x := congrArg Prod.snd hp
  exact hsnd ▸ Set.mem_range_self (⟨p.1.1 ∘ p.1.2, p.2⟩ : C)

end StratificationBridges

/-! ### Kanovei's $\kappa$-Souslin $\mathbb{G}_0$ Dichotomy -/

section KappaSouslinDichotomy

private lemma card_option_nat_prod_list_discrete_le {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0 ≤ κ) :
    #(Option (ℕ × List (Cardinal.Discrete κ))) ≤ κ := by
  let K := Cardinal.Discrete κ
  have _ : Nonempty K := Cardinal.nonempty_discrete_of_pos (Cardinal.aleph0_pos.trans_le hκ)
  have hlist : #(List K) ≤ κ := by
    rw [Cardinal.mk_list_eq_max, Cardinal.card_discrete]
    exact max_le hκ le_rfl
  have hprod : #(ℕ × List K) ≤ κ := by
    rw [Cardinal.mk_prod, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
    exact (mul_le_mul_of_nonneg_left hlist zero_le).trans_eq
      ((Cardinal.mul_eq_max_of_aleph0_le_right Cardinal.aleph0_ne_zero hκ).trans
        (max_eq_right hκ))
  rw [Cardinal.mk_option]
  have hone : (1 : Cardinal.{v}) ≤ κ := one_le_aleph0.trans hκ
  exact (add_le_add hprod hone).trans_eq
    ((Cardinal.add_eq_max hκ).trans (max_eq_left le_rfl))

/-- **The $\kappa$-Souslin $\mathbb{G}_0$ dichotomy**: if `κ` is an infinite cardinal, `X` is a
Hausdorff space, and `G ⊆ X × X` is `Cardinal.Discrete κ`-Souslin, then at least one of the
following holds:
1. There exists a `κ⁺`-Borel map `c : X → Cardinal.Discrete κ` that is a coloring of `G`.
2. There exists a continuous digraph homomorphism `π : (ℕ → Bool) → X` from `gZero` to `G`.

Note: this generalizes the digraph case (`IsDigraph G`) since irreflexivity is not required in the
proof (any self-loop `(x, x) ∈ G` admits the constant continuous homomorphism `fun _ ↦ x`). -/
theorem kappaSouslin_gZero_dichotomy
    {κ : Cardinal.{v}} (hκ : Cardinal.aleph0 ≤ κ)
    {X : Type u} [TopologicalSpace X] [T2Space X]
    {G : Set (X × X)}
    (hG : Descriptive.IsKappaSouslin (Cardinal.Discrete κ) G) :
    (∃ c : X → Cardinal.Discrete κ,
      Descriptive.IsKappaPlusBorelMap κ c ∧ IsColoring G c) ∨
    (∃ π : (ℕ → Bool) → X,
      Continuous π ∧ IsDigraphHom gZero G π) := by
  classical
  let K := Cardinal.Discrete κ
  have _ : Nontrivial K := Cardinal.nontrivial_discrete_of_one_lt (one_lt_aleph0.trans_le hκ)
  obtain ⟨G', hG'⟩ := IsKappaSouslin.exists_isStratification hG
  rcases uniform_gZero_dichotomy hκ hG'.hasUniformlyAnalyticSections with
    ⟨⟨c', hc'_qb, hc'_col⟩, -⟩ | ⟨⟨σ, π, hπ_cont, hπ_hom⟩, -⟩
  · refine Or.inl ?_
    let A : Set X := {x : X | ∃ y : X, (x, y) ∈ G ∨ (y, x) ∈ G}
    have hA_ks : Descriptive.IsKappaSouslin K A := isKappaSouslin_activeVertices hG
    have hA_univ : Descriptive.IsKappaSouslin K (Set.univ : Set A) :=
      (Descriptive.isKappaSouslin_subtype_univ_iff K).mpr hA_ks
    let incl : (ℕ → K) × A → (ℕ → K) × X := Prod.map id Subtype.val
    have hincl_cont : Continuous incl := continuous_id.prodMap continuous_subtype_val
    let B : ℕ → Set ((ℕ → K) × X) := fun n ↦ c' ⁻¹' {n}
    let BSub : ℕ → Set ((ℕ → K) × A) := fun n ↦ incl ⁻¹' (B n)
    have hB_qb : ∀ n : ℕ, Descriptive.IsQuasiBorel (B n) :=
      Descriptive.isQuasiBorelMap_nat_iff.mp hc'_qb
    have hBSub_qb : ∀ n : ℕ, Descriptive.IsQuasiBorel (BSub n) :=
      fun n ↦ (hB_qb n).preimage hincl_cont
    have hmem_trace : ∀ (n : ℕ) (s : List K) (a : A),
        a ∈ categoryTrace K s (BSub n) ↔ a.1 ∈ categoryTrace K s (B n) := by
      intro n s a
      simp only [mem_categoryTrace_iff]
      rfl
    choose C hC_kb hC_eq using fun p : ℕ × List K ↦
      (isKappaPlusBorel_categoryTrace hκ hA_univ (hBSub_qb p.1) p.2).exists_eq_preimage_subtypeVal
    have hTrace_indep : ∀ (n : ℕ) (s : List K),
        SetRel.IsIndependent G (categoryTrace K s (B n)) := by
      intro n s
      refine isIndependent_categoryTrace hG' (fun σ ↦ ?_) s
      rw [SetRel.isIndependent_iff]
      intro x hx y hy hxy
      have hx' : c' (σ, x) = n := hx
      have hy' : c' (σ, y) = n := hy
      exact isColoring_iff.mp (hc'_col σ) hxy (hx'.trans hy'.symm)
    have hC_indep : ∀ p : ℕ × List K, SetRel.IsIndependent G (C p) := by
      intro p
      rw [SetRel.isIndependent_iff]
      intro x hxC y hyC hxy
      have hxA : x ∈ A := ⟨y, Or.inl hxy⟩
      have hyA : y ∈ A := ⟨x, Or.inr hxy⟩
      have hx_tr : x ∈ categoryTrace K p.2 (B p.1) := by
        rw [← hmem_trace p.1 p.2 ⟨x, hxA⟩, hC_eq p]
        exact hxC
      have hy_tr : y ∈ categoryTrace K p.2 (B p.1) := by
        rw [← hmem_trace p.1 p.2 ⟨y, hyA⟩, hC_eq p]
        exact hyC
      exact SetRel.isIndependent_iff.mp (hTrace_indep p.1 p.2) hx_tr hy_tr hxy
    have hcard_opt : #(Option (ℕ × List K)) ≤ κ := card_option_nat_prod_list_discrete_le hκ
    have hcard_prod : #(ℕ × List K) ≤ κ :=
      (Cardinal.mk_le_of_injective (f := some) (Option.some_injective (α := ℕ × List K))).trans
        hcard_opt
    let C' : Set X := (⋃ p : ℕ × List K, C p)ᶜ
    have hC'_kb : Descriptive.IsKappaPlusBorel κ C' :=
      (Descriptive.IsKappaPlusBorel.iUnion (by simpa using hcard_prod) hC_kb).compl
    have hBSub_univ : (⋃ n : ℕ, BSub n) = Set.univ := by
      ext ⟨σ, a⟩
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, BSub, B, incl, Prod.map_apply, id_eq,
        Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨c' (σ, a.1), rfl⟩
    have hAC'_disj : ∀ x ∈ A, x ∉ C' := by
      intro x hxA hxC'
      let a : A := ⟨x, hxA⟩
      have ha_univ : a ∈ categoryTrace K [] (⋃ n : ℕ, BSub n) := by
        rw [hBSub_univ, mem_categoryTrace_iff]
        have hemp : PiNat.wordCylinder ([] : List K) \ horizSection Set.univ a = ∅ := by
          ext σ
          simp
        rw [hemp]
        exact IsMeagre.empty
      obtain ⟨n, s, hns⟩ :=
        exists_nonempty_wordCylinder_of_mem_categoryTrace_iUnion_nat hBSub_qb ha_univ
      have hx_mem : x ∈ C (n, s) := by
        have ha_pre : a ∈ (Subtype.val : A → X) ⁻¹' C (n, s) := by
          rw [← hC_eq (n, s)]
          exact hns
        exact ha_pre
      exact hxC' (Set.mem_iUnion.mpr ⟨(n, s), hx_mem⟩)
    have hC'_indep : SetRel.IsIndependent G C' := by
      rw [SetRel.isIndependent_iff]
      intro x hxC' y _ hxy
      exact hAC'_disj x ⟨y, Or.inl hxy⟩ hxC'
    let E : Option (ℕ × List K) → Set X := fun o ↦
      match o with
      | none => C'
      | some p => C p
    have hE_kb : ∀ o, Descriptive.IsKappaPlusBorel κ (E o) := by
      rintro (_ | p)
      · exact hC'_kb
      · exact hC_kb p
    have hE_indep : ∀ o, SetRel.IsIndependent G (E o) := by
      rintro (_ | p)
      · exact hC'_indep
      · exact hC_indep p
    have hE_cov : (⋃ o, E o) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hx : x ∈ ⋃ p : ℕ × List K, C p
      · obtain ⟨p, hxp⟩ := Set.mem_iUnion.mp hx
        exact ⟨some p, hxp⟩
      · exact ⟨none, hx⟩
    obtain ⟨c, hc_kb, hc_col⟩ :=
      Descriptive.exists_isKappaPlusBorelMap_discrete_of_cover
        (G := (G : SetRel X X)) hκ (by simpa using hcard_opt) hE_kb hE_indep hE_cov
    exact ⟨c, hc_kb, isColoring_iff.mpr hc_col⟩
  · refine Or.inr ⟨π, hπ_cont, isDigraphHom_iff.mpr fun a b hab ↦ ?_⟩
    exact hG'.snd_mem (isDigraphHom_iff.mp hπ_hom hab)

/-! ### Intended-Domain Non-Vacuity and Sharpness Witnesses -/

private lemma not_isKappaSouslin_nat_of_surjective_discrete_alephOne {Y : Type*}
    [TopologicalSpace Y] {G : Set Y}
    (p : Y → Cardinal.Discrete (Cardinal.aleph.{0} 1)) (hp_cont : Continuous p)
    (hp_surj : ∀ α : Cardinal.Discrete (Cardinal.aleph.{0} 1), ∃ y ∈ G, p y = α) :
    ¬ Descriptive.IsKappaSouslin ℕ G := by
  intro hG_nat
  have h_univ :
      Descriptive.IsKappaSouslin ℕ
        (Set.univ : Set (Cardinal.Discrete (Cardinal.aleph.{0} 1))) := by
    have himg : p '' G = Set.univ := by
      ext α
      simp only [Set.mem_image, Set.mem_univ, iff_true]
      exact hp_surj α
    rw [← himg]
    exact hG_nat.image hp_cont
  exact Descriptive.nontrivial_discrete_alephOne_isKappaSouslin_and_not_nat.2.2 h_univ

private lemma isKappaSouslin_gZero (K : Type*) [TopologicalSpace K] [DiscreteTopology K]
    [Infinite K] :
    Descriptive.IsKappaSouslin K gZero := by
  classical
  obtain ⟨e, he_inj⟩ := Infinite.natEmbedding K
  obtain ⟨k₀, k₁, hkne⟩ := exists_pair_ne K
  let decodeBool : K → Bool := fun k ↦ decide (k = k₁)
  have hdec_cont : Continuous decodeBool := continuous_of_discreteTopology
  let decodeCantor : (ℕ → K) → (ℕ → Bool) := fun σ i ↦ decodeBool (σ (i + 1))
  have hdecC_cont : Continuous decodeCantor :=
    continuous_pi fun i ↦ hdec_cont.comp (continuous_apply (i + 1))
  let C : Set (ℕ → K) := {σ : ℕ → K | σ 0 ∈ Set.range e}
  have hC : IsClosed C :=
    (isClosed_discrete (Set.range e)).preimage (continuous_apply 0)
  let idxOf : C → ℕ := fun σ ↦ σ.2.choose
  have hidx_eq : ∀ (σ : C) (n : ℕ), σ.1 0 = e n → idxOf σ = n :=
    fun σ n hn ↦ he_inj (σ.2.choose_spec.trans hn)
  let φ : C → (ℕ → Bool) × (ℕ → Bool) := fun σ ↦
    (PiNat.prependWord (TauCeti.canonicalWord (idxOf σ) ++ [false]) (decodeCantor σ.1),
     PiNat.prependWord (TauCeti.canonicalWord (idxOf σ) ++ [true]) (decodeCantor σ.1))
  have hφ_cont : Continuous φ := by
    refine continuous_iff_continuousAt.mpr fun σ₀ ↦ ?_
    let n₀ := idxOf σ₀
    let U : Set C := (fun σ : C ↦ σ.1 0) ⁻¹' {σ₀.1 0}
    have hUo : IsOpen U :=
      (isOpen_discrete {σ₀.1 0}).preimage ((continuous_apply 0).comp continuous_subtype_val)
    have hσ₀U : σ₀ ∈ U := rfl
    let ψ : C → (ℕ → Bool) × (ℕ → Bool) := fun σ ↦
      (PiNat.prependWord (TauCeti.canonicalWord n₀ ++ [false]) (decodeCantor σ.1),
       PiNat.prependWord (TauCeti.canonicalWord n₀ ++ [true]) (decodeCantor σ.1))
    have hψ_cont : Continuous ψ :=
      ((PiNat.continuous_prependWord _).comp (hdecC_cont.comp continuous_subtype_val)).prodMk
        ((PiNat.continuous_prependWord _).comp (hdecC_cont.comp continuous_subtype_val))
    refine hψ_cont.continuousAt.congr (Filter.eventually_of_mem (hUo.mem_nhds hσ₀U) ?_)
    intro σ hσU
    have hσU' : σ.1 0 = σ₀.1 0 := hσU
    have hn : idxOf σ = n₀ := hidx_eq σ n₀ (hσU'.trans σ₀.2.choose_spec.symm)
    dsimp only [φ, ψ]
    rw [hn]
  refine ⟨C, hC, φ, hφ_cont, ?_⟩
  ext ⟨x, y⟩
  simp only [Set.mem_range, mem_gZero_iff, Subtype.exists]
  constructor
  · rintro ⟨σ, hσC, hφeq⟩
    rcases Prod.mk.inj hφeq with ⟨rfl, rfl⟩
    exact ⟨idxOf ⟨σ, hσC⟩, decodeCantor σ, rfl, rfl⟩
  · rintro ⟨n, c, rfl, rfl⟩
    let σ : ℕ → K := fun i ↦
      match i with
      | 0 => e n
      | i + 1 => if c i then k₁ else k₀
    have hσC : σ ∈ C := ⟨n, rfl⟩
    have hdec_σ : decodeCantor σ = c := by
      ext i
      cases hci : c i <;> simp [decodeCantor, decodeBool, σ, hci, hkne]
    have hidx_σ : idxOf ⟨σ, hσC⟩ = n := hidx_eq ⟨σ, hσC⟩ n rfl
    refine ⟨σ, hσC, ?_⟩
    dsimp only [φ]
    rw [hidx_σ, hdec_σ]

/-- Intended-domain non-vacuity witnesses for `kappaSouslin_gZero_dichotomy` at the uncountable
cardinal `κ = ℵ₁`:
1. On the uncountable discrete Hausdorff space `K = Cardinal.Discrete ℵ₁`, `neDigraph K` is a
   nonempty `K`-Souslin digraph that is **not** `ℕ`-Souslin, admits a `κ⁺`-Borel `K`-coloring,
   and admits no continuous homomorphism from `gZero`.
2. On the uncountable Hausdorff product `K × (ℕ → Bool)`, the fiberwise `gZero` digraph is a
   nonempty `K`-Souslin digraph that is **not** `ℕ`-Souslin and admits a continuous homomorphism
   from `gZero`. -/
theorem kappaSouslin_gZero_dichotomy_witnesses :
    (∃ (G₁ : Set (Cardinal.Discrete (Cardinal.aleph.{0} 1) ×
          Cardinal.Discrete (Cardinal.aleph.{0} 1))),
        IsDigraph G₁ ∧ G₁.Nonempty ∧
        Descriptive.IsKappaSouslin (Cardinal.Discrete (Cardinal.aleph.{0} 1)) G₁ ∧
        ¬ Descriptive.IsKappaSouslin ℕ G₁ ∧
        (∃ c : Cardinal.Discrete (Cardinal.aleph.{0} 1) →
            Cardinal.Discrete (Cardinal.aleph.{0} 1),
          Descriptive.IsKappaPlusBorelMap (Cardinal.aleph.{0} 1) c ∧ IsColoring G₁ c) ∧
        ¬ (∃ π : (ℕ → Bool) → Cardinal.Discrete (Cardinal.aleph.{0} 1),
          Continuous π ∧ IsDigraphHom gZero G₁ π)) ∧
    (∃ (G₂ : Set ((Cardinal.Discrete (Cardinal.aleph.{0} 1) × (ℕ → Bool)) ×
          (Cardinal.Discrete (Cardinal.aleph.{0} 1) × (ℕ → Bool)))),
        IsDigraph G₂ ∧ G₂.Nonempty ∧
        Descriptive.IsKappaSouslin (Cardinal.Discrete (Cardinal.aleph.{0} 1)) G₂ ∧
        ¬ Descriptive.IsKappaSouslin ℕ G₂ ∧
        (∃ π : (ℕ → Bool) → Cardinal.Discrete (Cardinal.aleph.{0} 1) × (ℕ → Bool),
          Continuous π ∧ IsDigraphHom gZero G₂ π)) := by
  classical
  let κ : Cardinal.{0} := Cardinal.aleph.{0} 1
  let K := Cardinal.Discrete κ
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_le_aleph 1
  have _ : Infinite K := Cardinal.infinite_discrete_of_aleph0_le hκ
  obtain ⟨k₀, k₁, hkne⟩ := exists_pair_ne K
  refine ⟨?_, ?_⟩
  · let G₁ : Set (K × K) := neDigraph K
    have hG₁_dig : IsDigraph G₁ := isDigraph_neDigraph K
    have hG₁_ne : G₁.Nonempty := ⟨(k₀, k₁), hkne⟩
    have hG₁_ks : Descriptive.IsKappaSouslin K G₁ := by
      let C₁ : Set (ℕ → K) := (fun σ : ℕ → K ↦ (σ 0, σ 1)) ⁻¹' {p : K × K | p.1 ≠ p.2}
      have hC₁ : IsClosed C₁ :=
        (isClosed_discrete {p : K × K | p.1 ≠ p.2}).preimage
          ((continuous_apply 0).prodMk (continuous_apply 1))
      refine ⟨C₁, hC₁, fun σ ↦ (σ.1 0, σ.1 1),
        ((continuous_apply 0).comp continuous_subtype_val).prodMk
          ((continuous_apply 1).comp continuous_subtype_val), ?_⟩
      ext ⟨a, b⟩
      simp only [Set.mem_range, Subtype.exists]
      constructor
      · rintro ⟨σ, hσ, hEq⟩
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact hσ
      · intro hab
        refine ⟨fun i ↦ if i = 0 then a else b, ?_, by simp⟩
        change (if (0 : ℕ) = 0 then a else b) ≠ (if (1 : ℕ) = 0 then a else b)
        simpa [G₁] using hab
    have hG₁_not_nat : ¬ Descriptive.IsKappaSouslin ℕ G₁ :=
      not_isKappaSouslin_nat_of_surjective_discrete_alephOne Prod.fst continuous_fst fun α ↦ by
        by_cases hα : α = k₀
        · exact ⟨(α, k₁), hα ▸ hkne, rfl⟩
        · exact ⟨(α, k₀), hα, rfl⟩
    have hG₁_col : ∃ c : K → K, Descriptive.IsKappaPlusBorelMap κ c ∧ IsColoring G₁ c :=
      ⟨id, continuous_id.isKappaPlusBorelMap κ, isColoring_iff.mpr fun _ _ h ↦ h⟩
    have hG₁_not_hom : ¬ ∃ π : (ℕ → Bool) → K, Continuous π ∧ IsDigraphHom gZero G₁ π := by
      rintro ⟨π, hπ_cont, hπ_hom⟩
      have hcompact : IsCompact (Set.range π) := isCompact_range hπ_cont
      have hfin : (Set.range π).Finite := hcompact.finite_of_discrete
      let _ : Fintype (Set.range π) := hfin.fintype
      let enc : Set.range π ≃ Fin (Fintype.card (Set.range π)) := Fintype.equivFin _
      let c : (ℕ → Bool) → ℕ := fun x ↦ (enc ⟨π x, Set.mem_range_self x⟩).1
      have hc_cont : Continuous c :=
        (continuous_of_discreteTopology (f := fun y : Set.range π ↦ (enc y).1)).comp
          (hπ_cont.subtype_mk _)
      refine not_exists_isQuasiBorelMap_isColoring_gZero
        ⟨c, hc_cont.isQuasiBorelMap, isColoring_iff.mpr fun x y hxy hc_eq ↦ ?_⟩
      have hfin_eq : enc ⟨π x, Set.mem_range_self x⟩ = enc ⟨π y, Set.mem_range_self y⟩ :=
        Fin.ext hc_eq
      have hπ_eq : π x = π y := congrArg Subtype.val (enc.injective hfin_eq)
      exact isDigraphHom_iff.mp hπ_hom hxy hπ_eq
    exact ⟨G₁, hG₁_dig, hG₁_ne, hG₁_ks, hG₁_not_nat, hG₁_col, hG₁_not_hom⟩
  · let G₂ : Set ((K × (ℕ → Bool)) × (K × (ℕ → Bool))) :=
      {p | p.1.1 = p.2.1 ∧ (p.1.2, p.2.2) ∈ gZero}
    have hG₂_dig : IsDigraph G₂ := fun ⟨_, x⟩ h ↦ isDigraph_gZero x h.2
    obtain ⟨x₀, y₀, hxy₀⟩ : ∃ x₀ y₀ : ℕ → Bool, (x₀, y₀) ∈ gZero :=
      ⟨PiNat.prependWord (TauCeti.canonicalWord 0 ++ [false]) (fun _ ↦ false),
       PiNat.prependWord (TauCeti.canonicalWord 0 ++ [true]) (fun _ ↦ false),
       mem_gZero_iff.mpr ⟨0, fun _ ↦ false, rfl, rfl⟩⟩
    have hG₂_ne : G₂.Nonempty := ⟨((k₀, x₀), (k₀, y₀)), rfl, hxy₀⟩
    have hG₂_ks : Descriptive.IsKappaSouslin K G₂ := by
      obtain ⟨Cg, hCg, φg, hφg_cont, hφg_range⟩ := isKappaSouslin_gZero K
      let tail : (ℕ → K) → (ℕ → K) := fun σ i ↦ σ (i + 1)
      have htail_cont : Continuous tail := continuous_pi fun i ↦ continuous_apply (i + 1)
      let C₂ : Set (ℕ → K) := tail ⁻¹' Cg
      have hC₂ : IsClosed C₂ := hCg.preimage htail_cont
      let φ₂ : C₂ → (K × (ℕ → Bool)) × (K × (ℕ → Bool)) := fun σ ↦
        let e := φg ⟨tail σ.1, σ.2⟩
        ((σ.1 0, e.1), (σ.1 0, e.2))
      have hφ₂_cont : Continuous φ₂ := by
        have he_cont : Continuous (fun σ : C₂ ↦ φg ⟨tail σ.1, σ.2⟩) :=
          hφg_cont.comp ((htail_cont.comp continuous_subtype_val).subtype_mk _)
        have h0_cont : Continuous (fun σ : C₂ ↦ σ.1 0) :=
          (continuous_apply 0).comp continuous_subtype_val
        exact (h0_cont.prodMk (continuous_fst.comp he_cont)).prodMk
          (h0_cont.prodMk (continuous_snd.comp he_cont))
      refine ⟨C₂, hC₂, φ₂, hφ₂_cont, ?_⟩
      ext ⟨⟨α, x⟩, ⟨β, y⟩⟩
      simp only [Set.mem_range, G₂, Set.mem_ofPred_eq, Subtype.exists]
      constructor
      · rintro ⟨σ, hσC, hEq⟩
        rcases Prod.mk.inj hEq with ⟨h1, h2⟩
        rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
        exact ⟨rfl, hφg_range ▸ Set.mem_range_self (⟨tail σ, hσC⟩ : Cg)⟩
      · rintro ⟨rfl, hxy⟩
        obtain ⟨⟨τ, hτCg⟩, hτeq⟩ := hφg_range.symm ▸ hxy
        let σ : ℕ → K := fun i ↦ match i with
          | 0 => α
          | i + 1 => τ i
        have hσC₂ : σ ∈ C₂ := hτCg
        refine ⟨σ, hσC₂, ?_⟩
        dsimp only [φ₂]
        have hsub : (⟨tail σ, hσC₂⟩ : Cg) = ⟨τ, hτCg⟩ := rfl
        rw [hsub, hτeq]
    have hG₂_not_nat : ¬ Descriptive.IsKappaSouslin ℕ G₂ :=
      not_isKappaSouslin_nat_of_surjective_discrete_alephOne (fun p ↦ p.1.1)
        (continuous_fst.comp continuous_fst) fun α ↦ ⟨((α, x₀), (α, y₀)), ⟨rfl, hxy₀⟩, rfl⟩
    have hG₂_hom : ∃ π : (ℕ → Bool) → K × (ℕ → Bool), Continuous π ∧ IsDigraphHom gZero G₂ π :=
      ⟨fun x ↦ (k₀, x), continuous_const.prodMk continuous_id,
        isDigraphHom_iff.mpr fun _ _ hxy ↦ ⟨rfl, hxy⟩⟩
    exact ⟨G₂, hG₂_dig, hG₂_ne, hG₂_ks, hG₂_not_nat, hG₂_hom⟩

/-- Sharpness of the inclusive disjunction (`∨`) in `kappaSouslin_gZero_dichotomy`: at the
continuum cardinal `κ = #(ℕ → Bool)`, `gZero` is a `Cardinal.Discrete κ`-Souslin digraph on
`ℕ → Bool` for which **both** branches hold simultaneously (`gZero` admits a `κ⁺`-Borel
`Cardinal.Discrete κ`-coloring via any bijection with `Cardinal.Discrete κ`, as well as the
identity continuous homomorphism from `gZero`). -/
theorem kappaSouslin_gZero_dichotomy_both_at_continuum :
    let κ : Cardinal.{0} := #(ℕ → Bool)
    Cardinal.aleph0 ≤ κ ∧
    IsDigraph gZero ∧
    Descriptive.IsKappaSouslin (Cardinal.Discrete κ) gZero ∧
    (∃ c : (ℕ → Bool) → Cardinal.Discrete κ,
      Descriptive.IsKappaPlusBorelMap κ c ∧ IsColoring gZero c) ∧
    (∃ π : (ℕ → Bool) → (ℕ → Bool),
      Continuous π ∧ IsDigraphHom gZero gZero π) := by
  classical
  let κ : Cardinal.{0} := #(ℕ → Bool)
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_le_mk (ℕ → Bool)
  have _ : Infinite (Cardinal.Discrete κ) := Cardinal.infinite_discrete_of_aleph0_le hκ
  obtain ⟨e⟩ := Cardinal.eq.mp (Cardinal.card_discrete κ).symm
  refine ⟨hκ, isDigraph_gZero, isKappaSouslin_gZero (Cardinal.Discrete κ),
    ⟨e, Descriptive.isKappaPlusBorelMap_iff.mpr fun y ↦ ?_,
      isColoring_iff.mpr fun x y hxy heq ↦ ?_⟩,
    ⟨id, continuous_id, isDigraphHom_id gZero⟩⟩
  · have hpre : e ⁻¹' {y} = {e.symm y} := by
      ext x
      simp [Equiv.eq_symm_apply]
    rw [hpre]
    exact isClosed_singleton.isKappaPlusBorel
  · have hxy_eq : x = y := e.injective heq
    subst hxy_eq
    exact isDigraph_gZero x hxy

end KappaSouslinDichotomy

end Papers.arxiv_2610_25587

end
