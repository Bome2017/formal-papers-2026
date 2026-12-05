module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Ji, Xiaoquan Xu, "Compact localization
   and co-sobriety of Smyth power spaces", arXiv:2610.14446, https://arxiv.org/abs/2610.14446v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.DomainTopology.StablyCompact
public import PaperLib.Topology.DomainTopology.WellFilterification
public import PaperLib.Topology.DomainTopology.OpenWellFiltered
import Mathlib.Order.Zorn

/-!
# Smyth Power Spaces, Sobriety, Saturated Subspaces, and Stable Compactness

This module formalizes Section 2 (Preliminaries) of Wei Ji and Xiaoquan Xu, *"Compact
localization and co-sobriety of Smyth power spaces"* (`arXiv:2610.14446`), on canonical
`PaperLib.Topology.DomainTopology` carriers (`SmythPowerSpace`, `IsCompactSaturated`,
`IsKIrreducible`, `CoSoberSpace`, `IsStablyCompactSpace`, `IsK1HausdorffSpace`, `KCSpace`).

## Main declarations

- `Papers.arxiv_2610_14446.coSoberSpace_of_locallyCompact_coherent` (`lem:lc-coherent`): every
  locally compact coherent $T_0$-space is co-sober.
- `Papers.arxiv_2610_14446.smyth_specializes_iff`,
  `Papers.arxiv_2610_14446.smyth_mem_closure_singleton_iff`,
  `Papers.arxiv_2610_14446.smyth_nhdsKer_singleton_eq` (`eq:smyth-order`): specialization and
  principal saturations in `SmythPowerSpace X` correspond to reverse inclusion.
- `Papers.arxiv_2610_14446.hofmannMislove_isCompactSaturated_sInter`,
  `Papers.arxiv_2610_14446.quasiSober_smythPowerSpace_of_quasiSober`,
  `Papers.arxiv_2610_14446.quasiSober_of_quasiSober_smythPowerSpace`,
  `Papers.arxiv_2610_14446.quasiSober_iff_quasiSober_smythPowerSpace` (`thm:sob-smyth`):
  Heckmann--Keimel / Schalk sobriety transfer for `SmythPowerSpace`.
- `Papers.arxiv_2610_14446.saturatedSubspaceSmythHomeomorph` (`lem:saturated-subspace`),
  `Papers.arxiv_2610_14446.isKIrreducible_preimage_of_stableUnderGeneralization`
  (`lem:kirr-subspace`), `Papers.arxiv_2610_14446.coSoberSpace_of_stableUnderGeneralization`
  (`lem:cosober-saturated`), `Papers.arxiv_2610_14446.principalSmythHomeomorph`
  (`eq:PSK-principal`): saturated subspace and principal saturation identifications.
- `Papers.arxiv_2610_14446.smythUnion`, `Papers.arxiv_2610_14446.continuous_smythUnion`
  (`lem:union-map`): the continuous union map $\mu_X : P_S(P_S(X)) \to P_S(X)$.
- `Papers.arxiv_2610_14446.compactSpace_smythPowerSpace`,
  `Papers.arxiv_2610_14446.isCoherentSpace_smythPowerSpace`,
  `Papers.arxiv_2610_14446.isStablyCompactSpace_smythPowerSpace` (`lem:stable-preserved`):
  preservation of stable compactness by `SmythPowerSpace`.
- `Papers.arxiv_2610_14446.isK1HausdorffSpace_of_t2Space`,
  `Papers.arxiv_2610_14446.kcSpace_of_isK1HausdorffSpace`,
  `Papers.arxiv_2610_14446.t1Space_of_kcSpace` (`lem:separation`): separation implications.
-/

public section

namespace Papers.arxiv_2610_14446

open Filter Function Set Topology TopologicalSpace

/-! ### 1. Co-sobriety of locally compact coherent spaces and Smyth order -/

/-- Lemma 2.1 (`lem:lc-coherent`, Zhao--He--Wang): every locally compact coherent $T_0$-space is
co-sober. -/
theorem coSoberSpace_of_locallyCompact_coherent
    (X : Type*) [TopologicalSpace X] [T0Space X] [LocallyCompactSpace X] [IsCoherentSpace X] :
    CoSoberSpace X :=
  CoSoberSpace.of_locallyCompactSpace_isCoherentSpace

section

variable {X : Type*} [TopologicalSpace X]

/-- Equation (1) (`eq:smyth-order`), specialization form: in `SmythPowerSpace X`, $L \leadsto K$
iff $L \subseteq K$. -/
@[scoped simp]
theorem smyth_specializes_iff {K L : SmythPowerSpace X} :
    L ⤳ K ↔ L.carrier ⊆ K.carrier :=
  UpperVietorisSpace.specializes_iff_subset (𝒢 := nonemptyCompactSaturateds X)
    fun _ h ↦ h.2.stableUnderGeneralization

/-- Equation (1) (`eq:smyth-order`), closure form: in `SmythPowerSpace X`, $K \in \mathrm{cl}\{L\}$
(i.e. $K \le_{P_S(X)} L$) iff $L \subseteq K$. -/
@[scoped simp]
theorem smyth_mem_closure_singleton_iff {K L : SmythPowerSpace X} :
    K ∈ closure ({L} : Set (SmythPowerSpace X)) ↔ L.carrier ⊆ K.carrier := by
  rw [← specializes_iff_mem_closure, smyth_specializes_iff]

/-- Principal saturation in `SmythPowerSpace X`: `L ∈ nhdsKer {K}` iff `L ⊆ K`. -/
theorem smyth_mem_nhdsKer_singleton_iff {K L : SmythPowerSpace X} :
    L ∈ nhdsKer ({K} : Set (SmythPowerSpace X)) ↔ L.carrier ⊆ K.carrier := by
  rw [mem_nhdsKer_singleton, smyth_specializes_iff]

/-- Principal saturation in `SmythPowerSpace X` as a set equality. -/
theorem smyth_nhdsKer_singleton_eq (K : SmythPowerSpace X) :
    nhdsKer ({K} : Set (SmythPowerSpace X)) = {L : SmythPowerSpace X | L.carrier ⊆ K.carrier} := by
  ext L
  exact smyth_mem_nhdsKer_singleton_iff

/-! ### 2. Sobriety transfer (`thm:sob-smyth`) via Hofmann--Mislove -/

/-- Hofmann--Mislove theorem on any `QuasiSober` space: every Scott-open filter `ℱ` of open sets
has a compact saturated intersection `K = ⋂ U ∈ ℱ, U` satisfying `K ⊆ U → U ∈ ℱ`. -/
theorem hofmannMislove_isCompactSaturated_sInter [QuasiSober X] (ℱ : Set (Opens X))
    (htop : ⊤ ∈ ℱ)
    (hupper : ∀ ⦃U V : Opens X⦄, U ∈ ℱ → U ≤ V → V ∈ ℱ)
    (hinf : ∀ ⦃U V : Opens X⦄, U ∈ ℱ → V ∈ ℱ → U ⊓ V ∈ ℱ)
    (hscott : ∀ ⦃𝒟 : Set (Opens X)⦄, 𝒟.Nonempty → DirectedOn (· ≤ ·) 𝒟 →
      sSup 𝒟 ∈ ℱ → ∃ U ∈ 𝒟, U ∈ ℱ) :
    IsCompactSaturated (⋂ U ∈ ℱ, (U : Set X)) ∧
      ∀ U : Opens X, (⋂ V ∈ ℱ, (V : Set X)) ⊆ (U : Set X) → U ∈ ℱ := by
  let K : Set X := ⋂ U ∈ ℱ, (U : Set X)
  have hK_mem : ∀ U : Opens X, K ⊆ (U : Set X) → U ∈ ℱ := by
    intro U hKU
    by_contra hUnot
    let 𝒮 : Set (Opens X) := {V : Opens X | U ≤ V ∧ V ∉ ℱ}
    have hzorn : ∃ M ∈ 𝒮, ∀ V ∈ 𝒮, M ≤ V → V ≤ M := by
      obtain ⟨M, hM⟩ := zorn_le₀ 𝒮 fun c hc𝒮 hchain ↦ by
        rcases c.eq_empty_or_nonempty with rfl | hcne
        · exact ⟨U, ⟨le_rfl, hUnot⟩, fun _ h ↦ h.elim⟩
        · refine ⟨sSup c, ⟨?_, ?_⟩, fun V hVc ↦ le_sSup hVc⟩
          · obtain ⟨V₀, hV₀c⟩ := hcne
            exact (hc𝒮 hV₀c).1.trans (le_sSup hV₀c)
          · intro hsup
            obtain ⟨V, hVc, hVF⟩ := hscott hcne hchain.directedOn hsup
            exact (hc𝒮 hVc).2 hVF
      exact ⟨M, hM.prop, fun V hV hMV ↦ hM.le_of_ge hV hMV⟩
    obtain ⟨M, ⟨hUM, hMnot⟩, hMmax⟩ := hzorn
    have hMc_ne : ((M : Set X)ᶜ).Nonempty := by
      rw [nonempty_compl]
      intro hMuniv
      have hMtop : M = ⊤ := Opens.ext hMuniv
      exact hMnot (hMtop ▸ htop)
    have hMc_irr : IsIrreducible (M : Set X)ᶜ := by
      refine ⟨hMc_ne, isPreirreducible_iff_isClosed_union_isClosed.mpr fun F₁ F₂ hF₁ hF₂ hsub ↦ ?_⟩
      by_contra! hboth
      have hnot₁ : ¬ (M : Set X)ᶜ ⊆ F₁ := hboth.1
      have hnot₂ : ¬ (M : Set X)ᶜ ⊆ F₂ := hboth.2
      let V₁ : Opens X := M ⊔ ⟨F₁ᶜ, hF₁.isOpen_compl⟩
      let V₂ : Opens X := M ⊔ ⟨F₂ᶜ, hF₂.isOpen_compl⟩
      have hV₁_mem : V₁ ∈ ℱ := by
        by_contra hV₁not
        have hV₁_le : V₁ ≤ M := hMmax V₁ ⟨hUM.trans le_sup_left, hV₁not⟩ le_sup_left
        apply hnot₁
        intro x hxM
        by_contra hxF₁
        exact hxM (hV₁_le (Or.inr hxF₁))
      have hV₂_mem : V₂ ∈ ℱ := by
        by_contra hV₂not
        have hV₂_le : V₂ ≤ M := hMmax V₂ ⟨hUM.trans le_sup_left, hV₂not⟩ le_sup_left
        apply hnot₂
        intro x hxM
        by_contra hxF₂
        exact hxM (hV₂_le (Or.inr hxF₂))
      have hinf_le : V₁ ⊓ V₂ ≤ M := by
        rintro x ⟨hx₁, hx₂⟩
        by_contra hxM
        rcases hx₁ with hxM' | hxF₁c
        · exact hxM hxM'
        · rcases hx₂ with hxM' | hxF₂c
          · exact hxM hxM'
          · rcases hsub hxM with hxF₁ | hxF₂
            · exact hxF₁c hxF₁
            · exact hxF₂c hxF₂
      exact hMnot (hupper (hinf hV₁_mem hV₂_mem) hinf_le)
    obtain ⟨x, hx⟩ := QuasiSober.sober hMc_irr M.isOpen.isClosed_compl
    have hcl_eq : closure ({x} : Set X) = (M : Set X)ᶜ := hx.def
    have hx_not_M : x ∉ (M : Set X) := by
      have : x ∈ (M : Set X)ᶜ := hcl_eq ▸ subset_closure (mem_singleton x)
      exact this
    have hxK : x ∈ K := by
      refine mem_iInter₂.mpr fun W hWF ↦ ?_
      by_contra hxW
      have hcl_sub : closure ({x} : Set X) ⊆ (W : Set X)ᶜ :=
        closure_minimal (singleton_subset_iff.mpr hxW) W.isOpen.isClosed_compl
      rw [hcl_eq] at hcl_sub
      have hWM : W ≤ M := fun z hzW ↦ by
        by_contra hzM
        exact hcl_sub hzM hzW
      exact hMnot (hupper hWF hWM)
    exact hx_not_M (hUM (hKU hxK))
  have hK_comp : IsCompact K := by
    refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hcov ↦ ?_
    classical
    let 𝒟 : Set (Opens X) :=
      Set.range fun s : Finset ι ↦ ⟨⋃ i ∈ s, U i, isOpen_biUnion fun i _ ↦ hUo i⟩
    have h𝒟ne : 𝒟.Nonempty := ⟨_, ∅, rfl⟩
    have h𝒟dir : DirectedOn (· ≤ ·) 𝒟 := by
      rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩
      refine ⟨_, ⟨s₁ ∪ s₂, rfl⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact mem_biUnion (Finset.mem_union_left s₂ hi) hxi
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact mem_biUnion (Finset.mem_union_right s₁ hi) hxi
    have hK_sSup : K ⊆ ((sSup 𝒟 : Opens X) : Set X) := by
      intro x hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov hx)
      rw [Opens.coe_sSup]
      exact mem_biUnion ⟨{i}, rfl⟩ (mem_biUnion (Finset.mem_singleton_self i) hxi)
    obtain ⟨_, ⟨s, rfl⟩, hsF⟩ := hscott h𝒟ne h𝒟dir (hK_mem (sSup 𝒟) hK_sSup)
    exact ⟨s, biInter_subset_of_mem hsF⟩
  have hK_sat : StableUnderGeneralization K := fun _ _ hxy hx ↦
    mem_iInter₂.mpr fun U hU ↦ U.isOpen.stableUnderGeneralization hxy (mem_iInter₂.mp hx U hU)
  exact ⟨⟨hK_comp, hK_sat⟩, hK_mem⟩

/-- Forward direction of Theorem 2.2 (`thm:sob-smyth`): if `X` is sober (`QuasiSober`), then
`SmythPowerSpace X` is sober. -/
theorem quasiSober_smythPowerSpace_of_quasiSober [QuasiSober X] :
    QuasiSober (SmythPowerSpace X) := by
  refine ⟨fun {ℱ} hℱ_irr hℱ_closed ↦ ?_⟩
  let 𝔉 : Set (Opens X) :=
    {U : Opens X | (ℱ ∩ UpperVietorisSpace.upperBox (U : Set X)).Nonempty}
  have htop : (⊤ : Opens X) ∈ 𝔉 := by
    obtain ⟨K, hKℱ⟩ := hℱ_irr.nonempty
    exact ⟨K, hKℱ, UpperVietorisSpace.mem_upperBox_iff.mpr (subset_univ _)⟩
  have hupper : ∀ ⦃U V : Opens X⦄, U ∈ 𝔉 → U ≤ V → V ∈ 𝔉 := by
    intro U V ⟨K, hKℱ, hKU⟩ hUV
    exact ⟨K, hKℱ, UpperVietorisSpace.upperBox_mono hUV hKU⟩
  have hinf : ∀ ⦃U V : Opens X⦄, U ∈ 𝔉 → V ∈ 𝔉 → U ⊓ V ∈ 𝔉 := by
    intro U V hU hV
    obtain ⟨K, hKℱ, hKU, hKV⟩ := hℱ_irr.isPreirreducible
      (UpperVietorisSpace.upperBox (U : Set X)) (UpperVietorisSpace.upperBox (V : Set X))
      (UpperVietorisSpace.isOpen_upperBox U.isOpen) (UpperVietorisSpace.isOpen_upperBox V.isOpen)
      hU hV
    exact ⟨K, hKℱ, (UpperVietorisSpace.upperBox_inter (U : Set X) (V : Set X)).symm ▸ ⟨hKU, hKV⟩⟩
  have hscott : ∀ ⦃𝒟 : Set (Opens X)⦄, 𝒟.Nonempty → DirectedOn (· ≤ ·) 𝒟 →
      sSup 𝒟 ∈ 𝔉 → ∃ U ∈ 𝒟, U ∈ 𝔉 := by
    intro 𝒟 h𝒟ne h𝒟dir ⟨K, hKℱ, hK_sSup⟩
    rw [UpperVietorisSpace.mem_upperBox_iff, Opens.coe_sSup] at hK_sSup
    have hK_cov : K.carrier ⊆ ⋃ U : 𝒟, (U.1 : Set X) := fun x hx ↦ by
      obtain ⟨U, hU𝒟, hxU⟩ := mem_iUnion₂.mp (hK_sSup hx)
      exact mem_iUnion.mpr ⟨⟨U, hU𝒟⟩, hxU⟩
    obtain ⟨s, hs⟩ := K.mem_family.2.isCompact.elim_finite_subcover
      (fun U : 𝒟 ↦ (U.1 : Set X)) (fun U ↦ U.1.isOpen) hK_cov
    have hex : ∀ t : Finset 𝒟, ∃ W ∈ 𝒟, ∀ U ∈ t, U.1 ≤ W := by
      classical
      intro t
      induction t using Finset.induction_on with
      | empty =>
        obtain ⟨W₀, hW₀⟩ := h𝒟ne
        exact ⟨W₀, hW₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
      | @insert a t _ ih =>
        obtain ⟨W₁, hW₁, ht⟩ := ih
        obtain ⟨W, hW, haW, hW₁W⟩ := h𝒟dir a.1 a.2 W₁ hW₁
        refine ⟨W, hW, fun U hU ↦ ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hUt
        · exact haW
        · exact (ht U hUt).trans hW₁W
    obtain ⟨W, hW𝒟, hWs⟩ := hex s
    have hKW : K.carrier ⊆ (W : Set X) := by
      intro x hx
      obtain ⟨U, hUs, hxU⟩ := mem_iUnion₂.mp (hs hx)
      exact hWs U hUs hxU
    exact ⟨W, hW𝒟, K, hKℱ, hKW⟩
  obtain ⟨hKcs, hK_mem⟩ := hofmannMislove_isCompactSaturated_sInter 𝔉 htop hupper hinf hscott
  let K₀_set : Set X := ⋂ U ∈ 𝔉, (U : Set X)
  have hK₀_ne : K₀_set.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    obtain ⟨L, _, hLbot⟩ := hK_mem ⊥ hemp.subset
    exact L.mem_family.1.ne_empty (subset_empty_iff.mp hLbot)
  let K₀ : SmythPowerSpace X := ⟨K₀_set, hK₀_ne, hKcs⟩
  have hK₀ℱ : K₀ ∈ ℱ := by
    by_contra hK₀not
    obtain ⟨_, ⟨U, hUo, rfl⟩, hK₀U, hUdisj⟩ :=
      UpperVietorisSpace.isTopologicalBasis_upperBox.exists_subset_of_mem_open hK₀not
        hℱ_closed.isOpen_compl
    obtain ⟨L, hLℱ, hLU⟩ := hK_mem ⟨U, hUo⟩ hK₀U
    exact hUdisj hLU hLℱ
  refine ⟨K₀, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hK₀ℱ) hℱ_closed) ?_⟩
  intro L hLℱ
  rw [smyth_mem_closure_singleton_iff]
  intro x hxK₀
  by_contra hxL
  have hLo : IsOpen (closure ({x} : Set X))ᶜ := isClosed_closure.isOpen_compl
  have hLsub : L.carrier ⊆ (closure ({x} : Set X))ᶜ := fun y hyL hycl ↦
    hxL (L.mem_family.2.stableUnderGeneralization (specializes_iff_mem_closure.mpr hycl) hyL)
  let U : Opens X := ⟨(closure ({x} : Set X))ᶜ, hLo⟩
  have hU𝔉 : U ∈ 𝔉 := ⟨L, hLℱ, hLsub⟩
  have hxU : x ∈ (U : Set X) := mem_iInter₂.mp hxK₀ U hU𝔉
  exact hxU (subset_closure (mem_singleton x))

/-- Reverse direction of Theorem 2.2 (`thm:sob-smyth`): if `SmythPowerSpace X` is quasi-sober,
then `X` is quasi-sober (and hence sober when `X` is $T_0$). -/
theorem quasiSober_of_quasiSober_smythPowerSpace
    (hsob : QuasiSober (SmythPowerSpace X)) :
    QuasiSober X := by
  refine ⟨fun {F} hF_irr hF_closed ↦ ?_⟩
  let ℱ : Set (SmythPowerSpace X) := {K : SmythPowerSpace X | (K.carrier ∩ F).Nonempty}
  have hℱ_closed : IsClosed ℱ := by
    rw [← isOpen_compl_iff]
    have hcompl : ℱᶜ = UpperVietorisSpace.upperBox Fᶜ := by
      ext K
      simp [ℱ, UpperVietorisSpace.mem_upperBox_iff, subset_compl_iff_disjoint_right,
        Set.not_nonempty_iff_eq_empty, Set.disjoint_iff_inter_eq_empty]
    rw [hcompl]
    exact UpperVietorisSpace.isOpen_upperBox hF_closed.isOpen_compl
  have hℱ_irr : IsIrreducible ℱ := by
    refine ⟨?_, ?_⟩
    · obtain ⟨x, hxF⟩ := hF_irr.nonempty
      exact ⟨⟨nhdsKer ({x} : Set X), nhdsKer_singleton_mem_nonemptyCompactSaturateds x⟩,
        x, subset_nhdsKer (mem_singleton x), hxF⟩
    · rintro 𝒲₁ 𝒲₂ h𝒲₁ h𝒲₂ ⟨K₁, hK₁ℱ, hK₁𝒲₁⟩ ⟨K₂, hK₂ℱ, hK₂𝒲₂⟩
      obtain ⟨_, ⟨U₁, hU₁, rfl⟩, hK₁U₁, hU₁𝒲₁⟩ :=
        UpperVietorisSpace.isTopologicalBasis_upperBox.exists_subset_of_mem_open hK₁𝒲₁ h𝒲₁
      obtain ⟨_, ⟨U₂, hU₂, rfl⟩, hK₂U₂, hU₂𝒲₂⟩ :=
        UpperVietorisSpace.isTopologicalBasis_upperBox.exists_subset_of_mem_open hK₂𝒲₂ h𝒲₂
      obtain ⟨x₁, hx₁K₁, hx₁F⟩ := hK₁ℱ
      obtain ⟨x₂, hx₂K₂, hx₂F⟩ := hK₂ℱ
      obtain ⟨x, hxF, hxU₁, hxU₂⟩ := hF_irr.isPreirreducible U₁ U₂ hU₁ hU₂
        ⟨x₁, hx₁F, hK₁U₁ hx₁K₁⟩ ⟨x₂, hx₂F, hK₂U₂ hx₂K₂⟩
      let Kx : SmythPowerSpace X :=
        ⟨nhdsKer ({x} : Set X), nhdsKer_singleton_mem_nonemptyCompactSaturateds x⟩
      refine ⟨Kx, ⟨x, subset_nhdsKer (mem_singleton x), hxF⟩, ?_, ?_⟩
      · exact hU₁𝒲₁ (hU₁.nhdsKer_subset.mpr (singleton_subset_iff.mpr hxU₁))
      · exact hU₂𝒲₂ (hU₂.nhdsKer_subset.mpr (singleton_subset_iff.mpr hxU₂))
  obtain ⟨K₀, hK₀⟩ := @QuasiSober.sober (SmythPowerSpace X) _ hsob ℱ hℱ_irr hℱ_closed
  have hK₀ℱ : K₀ ∈ ℱ := hK₀.def ▸ subset_closure (mem_singleton K₀)
  obtain ⟨x, hxK₀, hxF⟩ := hK₀ℱ
  refine ⟨x, Subset.antisymm (closure_minimal (singleton_subset_iff.mpr hxF) hF_closed) ?_⟩
  intro y hyF
  let Ky : SmythPowerSpace X :=
    ⟨nhdsKer ({y} : Set X), nhdsKer_singleton_mem_nonemptyCompactSaturateds y⟩
  have hKyℱ : Ky ∈ ℱ := ⟨y, subset_nhdsKer (mem_singleton y), hyF⟩
  have hKy_cl : Ky ∈ closure ({K₀} : Set (SmythPowerSpace X)) := hK₀.def.symm ▸ hKyℱ
  have hsub : K₀.carrier ⊆ Ky.carrier := smyth_mem_closure_singleton_iff.mp hKy_cl
  exact specializes_iff_mem_closure.mp (mem_nhdsKer_singleton.mp (hsub hxK₀))

/-- Theorem 2.2 (`thm:sob-smyth`, Heckmann--Keimel / Schalk): for any space `X` (and in particular
any $T_0$-space), `X` is quasi-sober if and only if `SmythPowerSpace X` is quasi-sober. -/
theorem quasiSober_iff_quasiSober_smythPowerSpace :
    QuasiSober X ↔ QuasiSober (SmythPowerSpace X) :=
  ⟨fun _ ↦ quasiSober_smythPowerSpace_of_quasiSober, quasiSober_of_quasiSober_smythPowerSpace⟩

/-! ### 3. Saturated subspaces, $k$-irreducibility, and co-sobriety inheritance -/

private lemma image_mem_nonemptyCompactSaturateds_of_stableUnderGeneralization
    {Y : Set X} (hY : StableUnderGeneralization Y) (K : SmythPowerSpace Y) :
    ((↑) '' K.carrier : Set X) ∈ nonemptyCompactSaturateds X := by
  refine ⟨K.mem_family.1.image Subtype.val, K.mem_family.2.isCompact.image continuous_subtype_val,
    ?_⟩
  intro x y hxy hx
  rcases hx with ⟨a, haK, rfl⟩
  have hyY : y ∈ Y := hY hxy a.2
  have hya : (⟨y, hyY⟩ : Y) ⤳ a := IsInducing.subtypeVal.specializes_iff.mp hxy
  exact ⟨⟨y, hyY⟩, K.mem_family.2.stableUnderGeneralization hya haK, rfl⟩

private lemma preimage_mem_nonemptyCompactSaturateds_of_subset
    {Y : Set X} {K : SmythPowerSpace X} (hKY : K.carrier ⊆ Y) :
    ((↑) ⁻¹' K.carrier : Set Y) ∈ nonemptyCompactSaturateds Y := by
  obtain ⟨x, hxK⟩ := K.mem_family.1
  refine ⟨⟨⟨x, hKY hxK⟩, hxK⟩, IsEmbedding.subtypeVal.isCompact_iff.mpr ?_, ?_⟩
  · rw [Subtype.image_preimage_coe, inter_eq_right.mpr hKY]
    exact K.mem_family.2.isCompact
  · intro y₁ y₂ hsp hy₂
    exact K.mem_family.2.stableUnderGeneralization (hsp.map continuous_subtype_val) hy₂

/-- Lemma 2.3 (`lem:saturated-subspace`): for a saturated subspace `Y` of `X`, the identity map
induces a homeomorphism `SmythPowerSpace Y ≃ₜ {K : SmythPowerSpace X | K.carrier ⊆ Y}`. -/
def saturatedSubspaceSmythHomeomorph {Y : Set X} (hY : StableUnderGeneralization Y) :
    SmythPowerSpace Y ≃ₜ {K : SmythPowerSpace X | K.carrier ⊆ Y} where
  toFun K := ⟨⟨(↑) '' K.carrier,
      mem_nonemptyCompactSaturateds_iff.mp
        (image_mem_nonemptyCompactSaturateds_of_stableUnderGeneralization hY K)⟩,
    Subtype.coe_image_subset Y K.carrier⟩
  invFun L := ⟨(↑) ⁻¹' L.1.carrier,
    mem_nonemptyCompactSaturateds_iff.mp (preimage_mem_nonemptyCompactSaturateds_of_subset L.2)⟩
  left_inv K := by
    ext x
    simp
  right_inv L := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hx
      exact ⟨⟨x, L.2 hx⟩, hx, rfl⟩
  continuous_toFun := by
    rw [continuous_induced_rng, continuous_generateFrom_iff]
    rintro _ ⟨U, hUo, rfl⟩
    dsimp only [Function.comp_def]
    have hpre : (fun K : SmythPowerSpace Y ↦
        (⟨(↑) '' K.carrier, mem_nonemptyCompactSaturateds_iff.mp
          (image_mem_nonemptyCompactSaturateds_of_stableUnderGeneralization hY K)⟩ :
          SmythPowerSpace X)) ⁻¹' UpperVietorisSpace.upperBox U =
        UpperVietorisSpace.upperBox ((↑) ⁻¹' U : Set Y) := by
      ext K
      simp [UpperVietorisSpace.mem_upperBox_iff, image_subset_iff]
    rw [hpre]
    exact UpperVietorisSpace.isOpen_upperBox (hUo.preimage continuous_subtype_val)
  continuous_invFun := by
    rw [continuous_generateFrom_iff]
    rintro _ ⟨V, hVo, rfl⟩
    obtain ⟨U, hUo, hUV⟩ := isOpen_induced_iff.mp hVo
    have hpre : (fun L : {K : SmythPowerSpace X | K.carrier ⊆ Y} ↦
        (⟨(↑) ⁻¹' L.1.carrier, mem_nonemptyCompactSaturateds_iff.mp
          (preimage_mem_nonemptyCompactSaturateds_of_subset L.2)⟩ :
          SmythPowerSpace Y)) ⁻¹' UpperVietorisSpace.upperBox V =
        (Subtype.val : {K : SmythPowerSpace X | K.carrier ⊆ Y} → SmythPowerSpace X) ⁻¹'
          UpperVietorisSpace.upperBox U := by
      ext L
      change ((↑) ⁻¹' L.1.carrier : Set Y) ⊆ V ↔ L.1.carrier ⊆ U
      refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ hUV ▸ h hx⟩
      have hxV : (⟨x, L.2 hx⟩ : Y) ∈ V := h hx
      rwa [← hUV] at hxV
    rw [hpre]
    exact (UpperVietorisSpace.isOpen_upperBox hUo).preimage continuous_subtype_val

/-- Carrier formula for `saturatedSubspaceSmythHomeomorph`. -/
@[simp]
theorem saturatedSubspaceSmythHomeomorph_apply_carrier {Y : Set X}
    (hY : StableUnderGeneralization Y) (K : SmythPowerSpace Y) :
    ((saturatedSubspaceSmythHomeomorph hY K).1.carrier) = ((↑) '' K.carrier : Set X) := by
  rfl

/-- Carrier formula for `(saturatedSubspaceSmythHomeomorph hY).symm`. -/
@[simp]
theorem saturatedSubspaceSmythHomeomorph_symm_apply_carrier {Y : Set X}
    (hY : StableUnderGeneralization Y) (L : {K : SmythPowerSpace X | K.carrier ⊆ Y}) :
    (((saturatedSubspaceSmythHomeomorph hY).symm L).carrier) =
      ((↑) ⁻¹' L.1.carrier : Set Y) := by
  rfl

/-- Lemma 2.4 (`lem:kirr-subspace`): if `Y` is a saturated subspace of `X` and `G ∈ K-Irr(X)`
satisfies `G ⊆ Y`, then `((↑) ⁻¹' G : Set Y) ∈ K-Irr(Y)`. -/
theorem isKIrreducible_preimage_of_stableUnderGeneralization {Y : Set X}
    (hY : StableUnderGeneralization Y) {G : Set X} (hG : IsKIrreducible G) (hGY : G ⊆ Y) :
    IsKIrreducible ((↑) ⁻¹' G : Set Y) := by
  have hGcs : IsCompactSaturated G := hG.isCompactSaturated
  let K : SmythPowerSpace X := ⟨G, hG.nonempty, hGcs⟩
  have hpre_mem : ((↑) ⁻¹' G : Set Y) ∈ nonemptyCompactSaturateds Y :=
    preimage_mem_nonemptyCompactSaturateds_of_subset (K := K) hGY
  refine ⟨hpre_mem, fun G₁ G₂ hG₁ hG₂ heq ↦ ?_⟩
  let K₁ : SmythPowerSpace Y := ⟨G₁, hG₁⟩
  let K₂ : SmythPowerSpace Y := ⟨G₂, hG₂⟩
  have hm₁ := image_mem_nonemptyCompactSaturateds_of_stableUnderGeneralization hY K₁
  have hm₂ := image_mem_nonemptyCompactSaturateds_of_stableUnderGeneralization hY K₂
  have himg : G = ((↑) '' G₁ : Set X) ∪ ((↑) '' G₂ : Set X) := by
    rw [← image_union, ← heq, Subtype.image_preimage_coe, inter_eq_right.mpr hGY]
  rcases hG.2 hm₁ hm₂ himg with heq₁ | heq₂
  · left
    apply image_injective.mpr Subtype.val_injective
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hGY, heq₁]
  · right
    apply image_injective.mpr Subtype.val_injective
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hGY, heq₂]

/-- Lemma 2.5 (`lem:cosober-saturated`, Wen--Xu): every saturated subspace of a co-sober
$T_0$-space is co-sober. -/
theorem coSoberSpace_of_stableUnderGeneralization [CoSoberSpace X]
    {Y : Set X} (hY : StableUnderGeneralization Y) :
    CoSoberSpace Y := by
  have : T0Space Y := IsEmbedding.subtypeVal.t0Space
  refine ⟨fun {G} hG ↦ ?_⟩
  let K : SmythPowerSpace Y := ⟨G, hG.mem_nonemptyCompactSaturateds⟩
  have himg_mem := image_mem_nonemptyCompactSaturateds_of_stableUnderGeneralization hY K
  have himg_kirr : IsKIrreducible ((↑) '' G : Set X) := by
    refine ⟨himg_mem, fun G₁ G₂ hG₁ hG₂ heq ↦ ?_⟩
    have hsub₁ : G₁ ⊆ Y :=
      (subset_union_left.trans heq.symm.subset).trans (Subtype.coe_image_subset Y G)
    have hsub₂ : G₂ ⊆ Y :=
      (subset_union_right.trans heq.symm.subset).trans (Subtype.coe_image_subset Y G)
    have hpre₁ := preimage_mem_nonemptyCompactSaturateds_of_subset
      (K := (⟨G₁, hG₁⟩ : SmythPowerSpace X)) hsub₁
    have hpre₂ := preimage_mem_nonemptyCompactSaturateds_of_subset
      (K := (⟨G₂, hG₂⟩ : SmythPowerSpace X)) hsub₂
    have hpre : G = ((↑) ⁻¹' G₁ : Set Y) ∪ ((↑) ⁻¹' G₂ : Set Y) := by
      rw [← preimage_union, ← heq, preimage_image_eq _ Subtype.val_injective]
    rcases hG.2 hpre₁ hpre₂ hpre with heq₁ | heq₂
    · left
      have := congrArg (fun S : Set Y ↦ ((↑) '' S : Set X)) heq₁
      rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hsub₁] at this
    · right
      have := congrArg (fun S : Set Y ↦ ((↑) '' S : Set X)) heq₂
      rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hsub₂] at this
  obtain ⟨x, hx⟩ := CoSoberSpace.exists_eq_nhdsKer_singleton himg_kirr
  have hxG : x ∈ ((↑) '' G : Set X) := hx ▸ subset_nhdsKer (mem_singleton x)
  obtain ⟨x₀, _, rfl⟩ := hxG
  refine ⟨x₀, Subset.antisymm (fun y hyG ↦ ?_) (fun y hyker ↦ ?_)⟩
  · have hy_ker : (y : X) ∈ nhdsKer ({(x₀ : X)} : Set X) := hx ▸ mem_image_of_mem _ hyG
    exact mem_nhdsKer_singleton.mpr
      (IsInducing.subtypeVal.specializes_iff.mp (mem_nhdsKer_singleton.mp hy_ker))
  · have hyx : (y : X) ∈ nhdsKer ({(x₀ : X)} : Set X) :=
      mem_nhdsKer_singleton.mpr ((mem_nhdsKer_singleton.mp hyker).map continuous_subtype_val)
    rw [← hx] at hyx
    obtain ⟨z, hzG, hzy⟩ := hyx
    exact (Subtype.val_injective hzy) ▸ hzG

/-- Equation (2) (`eq:PSK-principal`): for `K : SmythPowerSpace X`, `SmythPowerSpace K.carrier`
is canonically homeomorphic to the principal saturation `nhdsKer {K}` in `SmythPowerSpace X`. -/
def principalSmythHomeomorph (K : SmythPowerSpace X) :
    SmythPowerSpace K.carrier ≃ₜ
      (nhdsKer ({K} : Set (SmythPowerSpace X)) : Set (SmythPowerSpace X)) :=
  (saturatedSubspaceSmythHomeomorph K.mem_family.2.stableUnderGeneralization).trans
    (Homeomorph.setCongr (smyth_nhdsKer_singleton_eq K).symm)

/-- Carrier formula for `principalSmythHomeomorph`. -/
@[simp]
theorem principalSmythHomeomorph_apply_carrier (K : SmythPowerSpace X)
    (L : SmythPowerSpace K.carrier) :
    ((principalSmythHomeomorph K L).1.carrier) = ((↑) '' L.carrier : Set X) := by
  rfl

/-- Carrier formula for `(principalSmythHomeomorph K).symm`. -/
@[simp]
theorem principalSmythHomeomorph_symm_apply_carrier (K : SmythPowerSpace X)
    (L : (nhdsKer ({K} : Set (SmythPowerSpace X)) : Set (SmythPowerSpace X))) :
    (((principalSmythHomeomorph K).symm L).carrier) = ((↑) ⁻¹' L.1.carrier : Set K.carrier) := by
  rfl

end

/-! ### 4. The union map $\mu_X$, stable compactness preservation, and separation (`lem:union-map`,
`lem:stable-preserved`, `lem:separation`) -/

/-- Lemma 2.6 (`lem:union-map`, Schalk): the union map $\mu_X : P_S(P_S(X)) \to P_S(X)$. -/
def smythUnion (X : Type*) [TopologicalSpace X] :
    SmythPowerSpace (SmythPowerSpace X) → SmythPowerSpace X :=
  fun 𝒜 : SmythPowerSpace (SmythPowerSpace X) ↦
  ⟨⋃ K ∈ 𝒜.carrier, (K : SmythPowerSpace X).carrier,
    by
      obtain ⟨K, hK⟩ := 𝒜.mem_family.1
      obtain ⟨x, hx⟩ := K.mem_family.1
      exact ⟨x, mem_biUnion hK hx⟩,
    ⟨UpperVietorisSpace.isCompact_biUnion_of_isCompact
        (fun _ (h : _ ∧ IsCompactSaturated _) ↦ h.2.isCompact) 𝒜.mem_family.2.isCompact,
      UpperVietorisSpace.stableUnderGeneralization_biUnion_carrier
        (fun _ (h : _ ∧ IsCompactSaturated _) ↦ h.2.stableUnderGeneralization) 𝒜.carrier⟩⟩

section

variable {X : Type*} [TopologicalSpace X]

/-- Carrier formula for `smythUnion`. -/
@[simp]
theorem smythUnion_carrier (𝒜 : SmythPowerSpace (SmythPowerSpace X)) :
    (smythUnion X 𝒜).carrier = ⋃ K ∈ 𝒜.carrier, K.carrier := by
  rfl

/-- Membership characterization for `smythUnion`. -/
theorem mem_smythUnion_iff {𝒜 : SmythPowerSpace (SmythPowerSpace X)} {x : X} :
    x ∈ (smythUnion X 𝒜).carrier ↔ ∃ K ∈ 𝒜.carrier, x ∈ K.carrier := by
  simp

/-- Continuity of the union map `smythUnion` (`lem:union-map`). -/
theorem continuous_smythUnion : Continuous (smythUnion X) := by
  rw [continuous_generateFrom_iff]
  rintro _ ⟨U, hUo, rfl⟩
  have hpre : smythUnion X ⁻¹' UpperVietorisSpace.upperBox U =
      UpperVietorisSpace.upperBox (UpperVietorisSpace.upperBox U) := by
    ext 𝒜
    change (⋃ K ∈ 𝒜.carrier, K.carrier) ⊆ U ↔ 𝒜.carrier ⊆ UpperVietorisSpace.upperBox U
    exact iUnion₂_subset_iff
  rw [hpre]
  exact UpperVietorisSpace.isOpen_upperBox (UpperVietorisSpace.isOpen_upperBox hUo)

/-- Compactness of `SmythPowerSpace X` whenever `X` is compact. -/
theorem compactSpace_smythPowerSpace [CompactSpace X] : CompactSpace (SmythPowerSpace X) := by
  by_cases hX : IsEmpty X
  · have : IsEmpty (SmythPowerSpace X) :=
      ⟨fun K ↦ let ⟨x, _⟩ := K.mem_family.1; hX.elim x⟩
    infer_instance
  · rw [not_isEmpty_iff] at hX
    let botPt : SmythPowerSpace X :=
      ⟨Set.univ, univ_nonempty, ⟨isCompact_univ, stableUnderGeneralization_univ⟩⟩
    refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} 𝒲 h𝒲o hcov ↦ ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ botPt))
    obtain ⟨_, ⟨U, _, rfl⟩, hbotU, hU𝒲⟩ :=
      UpperVietorisSpace.isTopologicalBasis_upperBox.exists_subset_of_mem_open hi (h𝒲o i)
    have hUuniv : U = Set.univ := eq_univ_of_univ_subset hbotU
    refine ⟨{i}, fun K _ ↦ mem_biUnion (Finset.mem_singleton_self i) (hU𝒲 ?_)⟩
    rw [UpperVietorisSpace.mem_upperBox_iff, hUuniv]
    exact subset_univ _

end

/-- Coherence of `SmythPowerSpace X` whenever `X` is coherent and weakly Hausdorff. -/
theorem isCoherentSpace_smythPowerSpace
    (X : Type*) [TopologicalSpace X] [WeaklyHausdorffSpace X] [IsCoherentSpace X] :
    IsCoherentSpace (SmythPowerSpace X) := by
  refine ⟨fun 𝒜₁ 𝒜₂ h𝒜₁ h𝒜₂ ↦ ?_⟩
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} 𝒲 h𝒲o hcov ↦ ?_,
    fun _ _ hsp ⟨hK₁, hK₂⟩ ↦
      ⟨h𝒜₁.stableUnderGeneralization hsp hK₁, h𝒜₂.stableUnderGeneralization hsp hK₂⟩⟩
  classical
  have hprod : IsCompact (𝒜₁ ×ˢ 𝒜₂) := h𝒜₁.isCompact.prod h𝒜₂.isCompact
  have hloc : ∀ p : SmythPowerSpace X × SmythPowerSpace X, p ∈ 𝒜₁ ×ˢ 𝒜₂ →
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ p.1.carrier ⊆ U ∧ p.2.carrier ⊆ V ∧
        ((U ∩ V = ∅) ∨
          ∃ i : ι, (UpperVietorisSpace.upperBox (U ∩ V) : Set (SmythPowerSpace X)) ⊆ 𝒲 i) := by
    rintro ⟨K₁, K₂⟩ ⟨hK₁, hK₂⟩
    by_cases hne : (K₁.carrier ∩ K₂.carrier).Nonempty
    · let K₁₂ : SmythPowerSpace X :=
        ⟨K₁.carrier ∩ K₂.carrier, hne, K₁.mem_family.2.inter K₂.mem_family.2⟩
      have hK₁₂_1 : K₁₂ ∈ 𝒜₁ :=
        h𝒜₁.stableUnderGeneralization (smyth_specializes_iff.mpr inter_subset_left) hK₁
      have hK₁₂_2 : K₁₂ ∈ 𝒜₂ :=
        h𝒜₂.stableUnderGeneralization (smyth_specializes_iff.mpr inter_subset_right) hK₂
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨hK₁₂_1, hK₁₂_2⟩)
      obtain ⟨_, ⟨W, hWo, rfl⟩, hK₁₂W, hW𝒲⟩ :=
        UpperVietorisSpace.isTopologicalBasis_upperBox.exists_subset_of_mem_open hi (h𝒲o i)
      obtain ⟨U, V, hUo, hVo, hK₁U, hK₂V, hUVW⟩ :=
        WeaklyHausdorffSpace.exists_open_superset_inter_subset
          K₁.mem_family.2 K₂.mem_family.2 hWo hK₁₂W
      refine ⟨U, V, hUo, hVo, hK₁U, hK₂V, Or.inr ⟨i, ?_⟩⟩
      exact (UpperVietorisSpace.upperBox_mono hUVW).trans hW𝒲
    · rw [not_nonempty_iff_eq_empty] at hne
      obtain ⟨U, V, hUo, hVo, hK₁U, hK₂V, hUV⟩ :=
        WeaklyHausdorffSpace.exists_open_superset_inter_subset
          K₁.mem_family.2 K₂.mem_family.2 isOpen_empty hne.subset
      exact ⟨U, V, hUo, hVo, hK₁U, hK₂V, Or.inl (subset_empty_iff.mp hUV)⟩
  let good : Set (SmythPowerSpace X × SmythPowerSpace X) → Prop := fun B ↦
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧
      B = (UpperVietorisSpace.upperBox U) ×ˢ (UpperVietorisSpace.upperBox V) ∧
      ((U ∩ V = ∅) ∨
        ∃ i : ι, (UpperVietorisSpace.upperBox (U ∩ V) : Set (SmythPowerSpace X)) ⊆ 𝒲 i)
  let ℬ : Set (Set (SmythPowerSpace X × SmythPowerSpace X)) := {B | good B}
  have hℬ_cov : 𝒜₁ ×ˢ 𝒜₂ ⊆ ⋃ B ∈ ℬ, B := fun p hp ↦ by
    obtain ⟨U, V, hUo, hVo, hp₁, hp₂, hdisj⟩ := hloc p hp
    exact mem_biUnion ⟨U, V, hUo, hVo, rfl, hdisj⟩ ⟨hp₁, hp₂⟩
  have hℬ_open : ∀ B ∈ ℬ, IsOpen B := by
    rintro _ ⟨U, V, hUo, hVo, rfl, _⟩
    exact (UpperVietorisSpace.isOpen_upperBox hUo).prod (UpperVietorisSpace.isOpen_upperBox hVo)
  obtain ⟨ℱ, hℱℬ, hℱfin, hℱcov⟩ := hprod.elim_finite_subcover_image hℬ_open hℬ_cov
  let idxOf : Set (SmythPowerSpace X × SmythPowerSpace X) → Finset ι := fun B ↦
    if hB : ∃ U V : Set X,
        B = (UpperVietorisSpace.upperBox U) ×ˢ (UpperVietorisSpace.upperBox V) ∧
          ∃ i : ι, (UpperVietorisSpace.upperBox (U ∩ V) : Set (SmythPowerSpace X)) ⊆ 𝒲 i then
      {hB.choose_spec.choose_spec.2.choose}
    else
      ∅
  refine ⟨hℱfin.toFinset.biUnion idxOf, fun K ⟨hK₁, hK₂⟩ ↦ ?_⟩
  obtain ⟨B, hBℱ, hKB⟩ := mem_iUnion₂.mp (hℱcov (show (K, K) ∈ 𝒜₁ ×ˢ 𝒜₂ from ⟨hK₁, hK₂⟩))
  obtain ⟨U, V, _, _, rfl, hdisj⟩ := hℱℬ hBℱ
  have hKU : K.carrier ⊆ U := hKB.1
  have hKV : K.carrier ⊆ V := hKB.2
  have hKUV : K.carrier ⊆ U ∩ V := subset_inter hKU hKV
  have hne : (U ∩ V).Nonempty := K.mem_family.1.mono hKUV
  rcases hdisj with hemp | ⟨i₁, hi₁⟩
  · exact False.elim (hne.ne_empty hemp)
  · have hex : ∃ U' V' : Set X,
        (UpperVietorisSpace.upperBox U : Set (SmythPowerSpace X)) ×ˢ
            (UpperVietorisSpace.upperBox V : Set (SmythPowerSpace X)) =
          (UpperVietorisSpace.upperBox U' : Set (SmythPowerSpace X)) ×ˢ
            (UpperVietorisSpace.upperBox V' : Set (SmythPowerSpace X)) ∧
          ∃ i : ι, (UpperVietorisSpace.upperBox (U' ∩ V') : Set (SmythPowerSpace X)) ⊆ 𝒲 i :=
      ⟨U, V, rfl, i₁, hi₁⟩
    let U' := hex.choose
    let V' := hex.choose_spec.choose
    have hBeq : (UpperVietorisSpace.upperBox U : Set (SmythPowerSpace X)) ×ˢ
          (UpperVietorisSpace.upperBox V : Set (SmythPowerSpace X)) =
        (UpperVietorisSpace.upperBox U' : Set (SmythPowerSpace X)) ×ˢ
          (UpperVietorisSpace.upperBox V' : Set (SmythPowerSpace X)) :=
      hex.choose_spec.choose_spec.1
    let i₀ := hex.choose_spec.choose_spec.2.choose
    have hi₀_sub :
        (UpperVietorisSpace.upperBox (U' ∩ V') : Set (SmythPowerSpace X)) ⊆ 𝒲 i₀ :=
      hex.choose_spec.choose_spec.2.choose_spec
    have hKB' : (K, K) ∈ (UpperVietorisSpace.upperBox U' : Set (SmythPowerSpace X)) ×ˢ
        (UpperVietorisSpace.upperBox V' : Set (SmythPowerSpace X)) := hBeq ▸ hKB
    have hKi₀ : K ∈ 𝒲 i₀ := hi₀_sub (subset_inter hKB'.1 hKB'.2)
    have hi₀_mem : i₀ ∈ idxOf
        ((UpperVietorisSpace.upperBox U : Set (SmythPowerSpace X)) ×ˢ
          (UpperVietorisSpace.upperBox V : Set (SmythPowerSpace X))) := by
      dsimp only [idxOf]
      split_ifs with hcond
      · exact Finset.mem_singleton_self _
      · exact absurd hex hcond
    exact mem_biUnion (Finset.mem_biUnion.mpr ⟨_, hℱfin.mem_toFinset.mpr hBℱ, hi₀_mem⟩) hKi₀

/-- Lemma 2.7 (`lem:stable-preserved`, Goubault-Larrecq): the Smyth power space of a stably
compact space is stably compact. -/
theorem isStablyCompactSpace_smythPowerSpace
    (X : Type*) [TopologicalSpace X] [IsStablyCompactSpace X] :
    IsStablyCompactSpace (SmythPowerSpace X) where
  toT0Space := instT0SpaceSmythPowerSpace X
  toCompactSpace := compactSpace_smythPowerSpace
  toLocallyCompactSpace := instLocallyCompactSpaceSmythPowerSpace X
  toIsCoherentSpace := isCoherentSpace_smythPowerSpace X
  toQuasiSober := quasiSober_smythPowerSpace_of_quasiSober

/-! ### 5. Separation implications (`lem:separation`) -/

section

variable {X : Type*} [TopologicalSpace X]

/-- Lemma 2.8 (`lem:separation`, part 1): every $T_2$ space is $k_1$-Hausdorff. -/
theorem isK1HausdorffSpace_of_t2Space [T2Space X] : IsK1HausdorffSpace X :=
  IsK1HausdorffSpace.of_t2Space

/-- Lemma 2.8 (`lem:separation`, part 2, Clontz--Williams): every $k_1$-Hausdorff space is a
$\mathrm{KC}$-space. -/
theorem kcSpace_of_isK1HausdorffSpace [IsK1HausdorffSpace X] : KCSpace X :=
  IsK1HausdorffSpace.kcSpace

/-- Lemma 2.8 (`lem:separation`, part 3): every $\mathrm{KC}$-space is a $T_1$-space. -/
theorem t1Space_of_kcSpace [KCSpace X] : T1Space X :=
  @instT1SpaceOfUSSpace X _ instUSSpaceOfKCSpace

end

end Papers.arxiv_2610_14446
