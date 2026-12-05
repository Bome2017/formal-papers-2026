module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkady Leiderman, Evgenii Reznichenko, and
   Ol'ga Sipacheva, "$\varkappa$-Fréchet--Urysohn and Baire subgroups of free topological
   groups", arXiv:2610.07401, https://arxiv.org/abs/2610.07401 (2026). Original paper copyright
   (c) 2026 Arkady Leiderman, Evgenii Reznichenko, and Ol'ga Sipacheva, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Topology.Cardinal.Defs
public import Papers.arxiv_2610_07401.FreeTopologicalGroupMaltsev

import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UnitInterval

/-!
# Baire and $\varkappa$-Fréchet–Urysohn Subgroups of Free Topological Groups

This module formalizes the main theorems of Leiderman, Reznichenko, and Sipacheva
(`arXiv:2610.07401`, Sections 5 and 6) under standard Lean axioms:

## Main declarations

* `Papers.arxiv_2610_07401.FreeTopologicalGroup.isClosed_and_isNowhereDense_preimage_wordBall`
  (Proposition 5.2): for any nontrivial variety $\mathscr{V}$, any
  Tychonoff space `X`, any nondiscrete subgroup $G \le F^{\mathscr{V}}(X)$, and any $n \in \omega$,
  the intersection $F_n^{\mathscr{V}}(X) \cap G$ is closed and nowhere dense in $G$.
* `Papers.arxiv_2610_07401.FreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup`
  (Theorem 5.3): for any full variety $\mathscr{V}$ and any Tychonoff space `X`,
  every Baire subgroup of $F^{\mathscr{V}}(X)$ is discrete.
* Theorem 5.4:
  `FreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup`,
  showing that for any full variety $\mathscr{V}$ and any Tychonoff space `X`, every
  $\varkappa$-Fréchet–Urysohn subgroup of $F^{\mathscr{V}}(X)$ is discrete.
* Corollary 5.5:
  `MarkovFreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup`,
  `MarkovFreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup`,
  `FreeAbelianTopologicalGroup.discreteTopology_of_baireSpace_subgroup`,
  `FreeAbelianTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup`,
  `BooleanFreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup`, and
  `BooleanFreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup`.
* Corollary 5.6:
  `FreeTopologicalGroup.tfae_discreteTopology_kappaFrechetUrysohnSpace_baireSpace`.
* Section 6:
  `Question1_DenseFrechetUrysohnOfKappaFrechetUrysohnGroup`,
  `Question2_DenseFrechetUrysohnOfCompactGroup`,
  `Question3_DenseCountablyTightOfCompactGroup`,
  `Question4_DenseSequentialOfCompactGroup`,
  `question2_implies_question4`, `question4_implies_question3`, and `question2_implies_question3`.

## Source correspondence

* `GR-ArX.tex` (`arXiv:2610.07401`):
  - Proposition 5.2 (`\label{new_old_proposition}`, lines 697–715):
    `FreeTopologicalGroup.isClosed_and_isNowhereDense_preimage_wordBall`.
  - Theorem 5.3 (`\label{t2}`, lines 719–723):
    `FreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup`.
  - Theorem 5.4 (`\label{t3}`, lines 729–733):
    `FreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup`.
  - Corollary 5.5 (`\label{cor:FAB}`, lines 740–744):
    `MarkovFreeTopologicalGroup.discreteTopology_of_*`,
    `FreeAbelianTopologicalGroup.discreteTopology_of_*`,
    `BooleanFreeTopologicalGroup.discreteTopology_of_*`.
  - Corollary 5.6 (`\label{cor:FVX-kfu}`, lines 746–762):
    `FreeTopologicalGroup.tfae_discreteTopology_kappaFrechetUrysohnSpace_baireSpace`.
  - Section 6 (`\label{sec:questions}`, lines 764–795):
    `Question1_DenseFrechetUrysohnOfKappaFrechetUrysohnGroup` through `question2_implies_question3`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

open Filter Set Topology PaperLib
open scoped Pointwise unitInterval

namespace Papers.arxiv_2610_07401

section TopologicalGroupHelpers

private lemma discreteTopology_of_continuous_injective {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    [DiscreteTopology Y] :
    DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  have heq : ({x} : Set X) = f ⁻¹' {f x} := by
    ext z
    simp [hf_inj.eq_iff]
  rw [heq]
  exact (isOpen_discrete _).preimage hf_cont

private lemma baireSpace_of_discreteTopology (Y : Type*) [TopologicalSpace Y]
    [DiscreteTopology Y] : BaireSpace Y where
  baire_property f hf_open hf_dense := by
    have huniv : (⋂ n : ℕ, f n) = Set.univ := by
      ext x
      simp only [Set.mem_iInter, Set.mem_univ, iff_true]
      intro n
      have hcl : f n = Set.univ :=
        (isClosed_discrete (f n)).closure_eq.symm.trans (hf_dense n).closure_eq
      rw [hcl]
      exact Set.mem_univ x
    rw [huniv]
    exact dense_univ

private lemma baireSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [hX : BaireSpace X] : BaireSpace Y where
  baire_property f hf_open hf_dense := by
    have hdense' : Dense (⋂ n : ℕ, e ⁻¹' f n) := by
      refine hX.baire_property (fun n ↦ e ⁻¹' f n)
        (fun n ↦ (hf_open n).preimage e.continuous) fun n ↦ ?_
      rw [dense_iff_inter_open]
      intro U hU hUne
      obtain ⟨_, ⟨x, hxU, rfl⟩, hxf⟩ :=
        (hf_dense n).inter_open_nonempty (e '' U) (e.isOpenMap U hU) (hUne.image e)
      exact ⟨x, hxU, hxf⟩
    rw [dense_iff_inter_open]
    intro V hV hVne
    obtain ⟨y, hyV⟩ := hVne
    have hpreV_ne : (e ⁻¹' V).Nonempty := ⟨e.symm y, by simpa using hyV⟩
    obtain ⟨x, hxeV, hx_inter⟩ :=
      hdense'.inter_open_nonempty (e ⁻¹' V) (hV.preimage e.continuous) hpreV_ne
    refine ⟨e x, hxeV, Set.mem_iInter.mpr fun n ↦ ?_⟩
    exact Set.mem_iInter.mp hx_inter n

private lemma coe_list_prod {G₀ : Type*} [Group G₀] (H : Subgroup G₀) (l : List H) :
    ((l.prod : H) : G₀) = (l.map Subtype.val).prod := by
  induction l with
  | nil => rfl
  | cons a t ih => simp

private lemma infinite_of_mem_nhds_one_of_not_discrete {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] (hnd : ¬DiscreteTopology G) {W : Set G}
    (hW : W ∈ 𝓝 (1 : G)) : W.Infinite := by
  intro hW_fin
  obtain ⟨O, hOW, hO_open, h1O⟩ := mem_nhds_iff.mp hW
  have hdiff_closed : IsClosed (W \ ({1} : Set G)) := (hW_fin.sdiff).isClosed
  have h1_open : IsOpen ({1} : Set G) := by
    have heq : ({1} : Set G) = O \ (W \ ({1} : Set G)) := by
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_sdiff, not_and, not_not]
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact ⟨h1O, fun _ ↦ rfl⟩
      · rintro ⟨hxO, hx1⟩
        exact hx1 (hOW hxO)
    rw [heq]
    exact hO_open.sdiff hdiff_closed
  apply hnd
  rw [discreteTopology_iff_isOpen_singleton]
  intro g
  have hmap : ({g} : Set G) = (Homeomorph.mulLeft g) '' ({1} : Set G) := by
    simp
  rw [hmap]
  exact (Homeomorph.mulLeft g).isOpenMap _ h1_open

private lemma exists_nhds_one_pow_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V₀ : Set G} (hV₀ : V₀ ∈ 𝓝 (1 : G)) (m : ℕ) :
    ∃ W ∈ 𝓝 (1 : G), W ^ m ⊆ V₀ := by
  let prodMap : (Fin m → G) → G := fun f ↦ (List.ofFn f).prod
  let rec hcont : ∀ (k : ℕ) (φ : (Fin m → G) → Fin k → G),
      (∀ i, Continuous (fun f ↦ φ f i)) → Continuous (fun f ↦ (List.ofFn (φ f)).prod)
    | 0, _, _ => by
      simpa using continuous_const
    | k + 1, φ, hφ => by
      have heq : (fun f ↦ (List.ofFn (φ f)).prod) =
          fun f ↦ φ f 0 * (List.ofFn (fun i : Fin k ↦ φ f i.succ)).prod := by
        ext f
        rw [List.ofFn_succ, List.prod_cons]
      rw [heq]
      exact (hφ 0).mul (hcont k (fun f i ↦ φ f i.succ) fun i ↦ hφ i.succ)
  have hprod_cont : Continuous prodMap :=
    hcont m (fun f i ↦ f i) fun i ↦ continuous_apply i
  have hprod_one : prodMap (fun _ ↦ (1 : G)) = 1 := by
    simp [prodMap, List.ofFn_const]
  have hpre : prodMap ⁻¹' V₀ ∈ 𝓝 (fun _ : Fin m ↦ (1 : G)) :=
    hprod_cont.continuousAt.preimage_mem_nhds (by simpa [hprod_one] using hV₀)
  rw [nhds_pi] at hpre
  obtain ⟨S, _, W_i, hW_i, hpi_sub⟩ := Filter.mem_pi.mp hpre
  refine ⟨⋂ i : Fin m, W_i i, Filter.iInter_mem.mpr hW_i, ?_⟩
  rintro x hx
  obtain ⟨f, rfl⟩ := Set.mem_pow.mp hx
  apply hpi_sub
  intro i _
  exact (Set.mem_iInter.mp (f i).2) i

private lemma kappaFrechetUrysohnSpace_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) [hX : KappaFrechetUrysohnSpace X] :
    KappaFrechetUrysohnSpace Y where
  mem_seqClosure_of_isOpen U hU y hy := by
    have heU : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
    have hey : e.symm y ∈ closure (e ⁻¹' U) := by
      have hpre : e ⁻¹' U = e.symm '' U := by
        ext x
        refine ⟨fun h ↦ ⟨e x, h, e.symm_apply_apply x⟩, ?_⟩
        rintro ⟨z, hz, rfl⟩
        change e (e.symm z) ∈ U
        simpa using hz
      rw [hpre]
      exact image_closure_subset_closure_image e.symm.continuous ⟨y, hy, rfl⟩
    obtain ⟨u, hu_mem, hu_lim⟩ := hX.mem_seqClosure_of_isOpen (e ⁻¹' U) heU hey
    refine ⟨fun n ↦ e (u n), fun n ↦ hu_mem n, ?_⟩
    have hcomp : Tendsto (fun n ↦ e (u n)) atTop (𝓝 (e (e.symm y))) :=
      (e.continuous.tendsto (e.symm y)).comp hu_lim
    simpa only [Homeomorph.apply_symm_apply] using hcomp

private lemma discreteTopology_of_continuousMulEquiv_subgroup {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (e : G₁ ≃ₜ* G₂)
    (hG₁ : ∀ H : Subgroup G₁, BaireSpace H → DiscreteTopology H)
    (K : Subgroup G₂) [BaireSpace K] :
    DiscreteTopology K := by
  let H : Subgroup G₁ := K.comap e.toMonoidHom
  let hHK : H ≃ₜ K :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by change e (e.symm y.1) ∈ K; simp⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun :=
        Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val)
          (fun y ↦ by change e (e.symm y.1) ∈ K; simp) }
  have : BaireSpace H := baireSpace_of_homeomorph hHK.symm
  have : DiscreteTopology H := hG₁ H this
  exact discreteTopology_of_continuous_injective hHK.symm.continuous hHK.symm.injective

private lemma discreteTopology_of_continuousMulEquiv_kfu_subgroup {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (e : G₁ ≃ₜ* G₂)
    (hG₁ : ∀ H : Subgroup G₁, KappaFrechetUrysohnSpace H → DiscreteTopology H)
    (K : Subgroup G₂) [KappaFrechetUrysohnSpace K] :
    DiscreteTopology K := by
  let H : Subgroup G₁ := K.comap e.toMonoidHom
  let hHK : H ≃ₜ K :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by change e (e.symm y.1) ∈ K; simp⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      continuous_toFun :=
        Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
      continuous_invFun :=
        Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val)
          (fun y ↦ by change e (e.symm y.1) ∈ K; simp) }
  have : KappaFrechetUrysohnSpace H := kappaFrechetUrysohnSpace_of_homeomorph hHK.symm
  have : DiscreteTopology H := hG₁ H this
  exact discreteTopology_of_continuous_injective hHK.symm.continuous hHK.symm.injective

end TopologicalGroupHelpers

/-! ### Proposition 5.2, Theorem 5.3, Theorem 5.4, and Corollaries 5.5–5.6 -/

namespace FreeTopologicalGroup

/-- **Proposition 5.2**: for any nontrivial variety `V`, any
Tychonoff (`T35Space`) space `X`, any nondiscrete subgroup `G` of `FreeTopologicalGroup V X`, and
any `n : ℕ`, the intersection $F_n^{\mathscr{V}}(X) \cap G$ is closed and nowhere dense in `G`. -/
theorem isClosed_and_isNowhereDense_preimage_wordBall (V : Group.Variety)
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : Subgroup (FreeTopologicalGroup V X)) (hnd : ¬DiscreteTopology G) (n : ℕ) :
    IsClosed ((Subtype.val : G → FreeTopologicalGroup V X) ⁻¹' wordBall V X n) ∧
    IsNowhereDense ((Subtype.val : G → FreeTopologicalGroup V X) ⁻¹' wordBall V X n) ∧
    interior ((Subtype.val : G → FreeTopologicalGroup V X) ⁻¹' wordBall V X n) = ∅ := by
  let F_G : Set G := (Subtype.val : G → FreeTopologicalGroup V X) ⁻¹' wordBall V X n
  have hclosed : IsClosed F_G := (isClosed_wordBall V X n).preimage continuous_subtype_val
  have hint_empty : interior F_G = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro g hg_int
    let U : Set G := interior F_G
    have hgU : g ∈ U := hg_int
    have hUF : U ⊆ F_G := interior_subset
    have hg_len : VarietyFreeGroup.wordLength V (g : FreeTopologicalGroup V X) ≤ n := hUF hgU
    let V₀ : Set G := (Homeomorph.mulLeft g⁻¹) '' U
    have hV₀_open : IsOpen V₀ := (Homeomorph.mulLeft g⁻¹).isOpenMap U isOpen_interior
    have h1V₀ : (1 : G) ∈ V₀ := ⟨g, hgU, inv_mul_cancel g⟩
    have hV₀_nhds : V₀ ∈ 𝓝 (1 : G) := hV₀_open.mem_nhds h1V₀
    have hV₀_sub : V₀ ⊆ (Subtype.val : G → FreeTopologicalGroup V X) ⁻¹' wordBall V X (2 * n) := by
      rintro _ ⟨u, huU, rfl⟩
      have hu_len : VarietyFreeGroup.wordLength V (u : FreeTopologicalGroup V X) ≤ n := hUF huU
      let gV : VarietyFreeGroup V X := g.1
      let uV : VarietyFreeGroup V X := u.1
      change VarietyFreeGroup.wordLength V (gV⁻¹ * uV) ≤ 2 * n
      calc VarietyFreeGroup.wordLength V (gV⁻¹ * uV)
          ≤ VarietyFreeGroup.wordLength V gV⁻¹ + VarietyFreeGroup.wordLength V uV :=
            VarietyFreeGroup.wordLength_mul_le V gV⁻¹ uV
        _ = VarietyFreeGroup.wordLength V gV + VarietyFreeGroup.wordLength V uV := by
            rw [VarietyFreeGroup.wordLength_inv V gV]
        _ ≤ n + n := Nat.add_le_add hg_len hu_len
        _ = 2 * n := (Nat.two_mul n).symm
    obtain ⟨W, hW_nhds, hW_pow⟩ := exists_nhds_one_pow_subset hV₀_nhds (2 * n + 1)
    have hW_inf : W.Infinite := infinite_of_mem_nhds_one_of_not_discrete hnd hW_nhds
    let M : Set (VarietyFreeGroup V X) := (Subtype.val : G → FreeTopologicalGroup V X) '' W
    have hM_inf : M.Infinite := hW_inf.image Subtype.val_injective.injOn
    have hM_pow : M ^ (2 * n + 1) ⊆ VarietyFreeGroup.wordBall V X (2 * n) := by
      rintro y hy
      obtain ⟨f, rfl⟩ := Set.mem_pow.mp hy
      choose w hwW hw_eq using fun i : Fin (2 * n + 1) ↦ (f i).2
      let fG : Fin (2 * n + 1) → ↥W := fun i ↦ ⟨w i, hwW i⟩
      let xG : G := (List.ofFn fun i : Fin (2 * n + 1) ↦ (fG i : G)).prod
      have hxG_mem : xG ∈ W ^ (2 * n + 1) := Set.mem_pow.mpr ⟨fG, rfl⟩
      have hxG_val : (xG : FreeTopologicalGroup V X) =
          (List.ofFn fun i : Fin (2 * n + 1) ↦ (f i : VarietyFreeGroup V X)).prod := by
        have hmap := coe_list_prod G (List.ofFn fun i : Fin (2 * n + 1) ↦ (fG i : G))
        rw [List.map_ofFn] at hmap
        change ((List.ofFn fun i : Fin (2 * n + 1) ↦ (fG i : G)).prod : G).1 = _
        rw [hmap]
        congr 1
        exact List.ofFn_inj.mpr (funext fun i ↦ hw_eq i)
      rw [← hxG_val]
      exact hV₀_sub (hW_pow hxG_mem)
    exact VarietyFreeGroup.not_pow_subset_wordBall_of_infinite V hM_inf (2 * n) hM_pow
  have hnowhere : IsNowhereDense F_G := by
    rw [IsNowhereDense, hclosed.closure_eq]
    exact hint_empty
  exact ⟨hclosed, hnowhere, hint_empty⟩

/-- **Theorem 5.3**: for any group variety `V` and any Tychonoff
(`T35Space`) space `X`, every Baire subgroup `G` of `FreeTopologicalGroup V X` is discrete. -/
theorem discreteTopology_of_baireSpace_subgroup (V : Group.Variety)
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : Subgroup (FreeTopologicalGroup V X)) [BaireSpace G] :
    DiscreteTopology G := by
  by_contra hnd
  let F : ℕ → Set G := fun n ↦ (Subtype.val : G → FreeTopologicalGroup V X) ⁻¹' wordBall V X n
  have hF_closed : ∀ n : ℕ, IsClosed (F n) :=
    fun n ↦ (isClosed_and_isNowhereDense_preimage_wordBall V X G hnd n).1
  have hF_int : ∀ n : ℕ, interior (F n) = ∅ :=
    fun n ↦ (isClosed_and_isNowhereDense_preimage_wordBall V X G hnd n).2.2
  have hF_cov : (⋃ n : ℕ, F n) = Set.univ := by
    rw [← Set.preimage_iUnion]
    have hcov : (⋃ n : ℕ, wordBall V X n) = Set.univ := VarietyFreeGroup.iUnion_wordBall_eq_univ V X
    rw [hcov, Set.preimage_univ]
  have hdense : Dense (⋃ n : ℕ, interior (F n)) :=
    dense_iUnion_interior_of_closed hF_closed hF_cov
  have hunion_empty : (⋃ n : ℕ, interior (F n)) = ∅ := by
    simp [hF_int]
  rw [hunion_empty, dense_iff_closure_eq, closure_empty] at hdense
  exact Set.empty_ne_univ hdense

/-- **Theorem 5.4**: for any group variety `V` and any Tychonoff
(`T35Space`) space `X`, every $\varkappa$-Fréchet–Urysohn subgroup `G` of
`FreeTopologicalGroup V X` is discrete. -/
theorem discreteTopology_of_kappaFrechetUrysohnSpace_subgroup (V : Group.Variety)
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : Subgroup (FreeTopologicalGroup V X)) [KappaFrechetUrysohnSpace G] :
    DiscreteTopology G := by
  by_contra hnd
  let F : ℕ → Set G := fun n ↦ (Subtype.val : G → FreeTopologicalGroup V X) ⁻¹' wordBall V X n
  have hF_closed : ∀ n : ℕ, IsClosed (F n) :=
    fun n ↦ (isClosed_and_isNowhereDense_preimage_wordBall V X G hnd n).1
  have hF_mono : Monotone F := fun m n hmn _ hx ↦ VarietyFreeGroup.wordBall_mono hmn hx
  have habs_G : AbsorbsConvergentSequences (Set.range F) := by
    have habs_sub := (absorbsConvergentSequences_wordBall V X).inter_subtype (G : Set _)
    intro seq a hconv
    obtain ⟨_, ⟨B₀, ⟨n, rfl⟩, rfl⟩, hsub⟩ := habs_sub seq a hconv
    exact ⟨F n, ⟨n, rfl⟩, hsub⟩
  obtain ⟨n, hn_nhds⟩ :=
    KappaFrechetUrysohnSpace.exists_mem_nhds_one_of_absorbs hF_closed hF_mono habs_G
  have h1_int : (1 : G) ∈ interior (F n) := mem_interior_iff_mem_nhds.mpr hn_nhds
  have hint_empty := (isClosed_and_isNowhereDense_preimage_wordBall V X G hnd n).2.2
  rw [hint_empty] at h1_int
  exact Set.notMem_empty (1 : G) h1_int

/-- **Corollary 5.6**: for any Tychonoff (`T35Space`) space `X` and any
nontrivial group variety `V`, the following four conditions are equivalent:
(i) `X` is discrete;
(ii) `FreeTopologicalGroup V X` is discrete;
(iii) `FreeTopologicalGroup V X` is $\varkappa$-Fréchet–Urysohn;
(iv) `FreeTopologicalGroup V X` is Baire. -/
theorem tfae_discreteTopology_kappaFrechetUrysohnSpace_baireSpace (V : Group.Variety)
    [IsNontrivialVariety V] (X : Type u) [TopologicalSpace X] [T35Space X] :
    [DiscreteTopology X,
     DiscreteTopology (FreeTopologicalGroup V X),
     KappaFrechetUrysohnSpace (FreeTopologicalGroup V X),
     BaireSpace (FreeTopologicalGroup V X)].TFAE := by
  tfae_have 1 → 2 := fun hX ↦ discreteTopology_of_discreteTopology V X
  tfae_have 2 → 3 := fun _ ↦ inferInstance
  tfae_have 2 → 4 := fun _ ↦ baireSpace_of_discreteTopology (FreeTopologicalGroup V X)
  tfae_have 3 → 2 := by
    intro _
    let eTop : FreeTopologicalGroup V X ≃ₜ (⊤ : Subgroup (FreeTopologicalGroup V X)) :=
      (Homeomorph.Set.univ (FreeTopologicalGroup V X)).symm
    have : KappaFrechetUrysohnSpace (⊤ : Subgroup (FreeTopologicalGroup V X)) :=
      kappaFrechetUrysohnSpace_of_homeomorph eTop
    have : DiscreteTopology (⊤ : Subgroup (FreeTopologicalGroup V X)) :=
      discreteTopology_of_kappaFrechetUrysohnSpace_subgroup V X ⊤
    exact discreteTopology_of_continuous_injective eTop.continuous eTop.injective
  tfae_have 4 → 2 := by
    intro _
    let eTop : FreeTopologicalGroup V X ≃ₜ (⊤ : Subgroup (FreeTopologicalGroup V X)) :=
      (Homeomorph.Set.univ (FreeTopologicalGroup V X)).symm
    have : BaireSpace (⊤ : Subgroup (FreeTopologicalGroup V X)) :=
      baireSpace_of_homeomorph eTop
    have : DiscreteTopology (⊤ : Subgroup (FreeTopologicalGroup V X)) :=
      discreteTopology_of_baireSpace_subgroup V X ⊤
    exact discreteTopology_of_continuous_injective eTop.continuous eTop.injective
  tfae_have 2 → 1 := fun _ ↦
    discreteTopology_of_continuous_injective (isEmbedding_of V X).continuous
      (isEmbedding_of V X).injective
  tfae_finish

end FreeTopologicalGroup

/-! ### Corollary 5.5: Free, Free Abelian, and Free Boolean Topological Groups -/

/-- **Corollary 5.5 (`\label{cor:FAB}`, for Markov free topological groups $F(X)$)**: every Baire
subgroup of `MarkovFreeTopologicalGroup X` is discrete for any Tychonoff space `X`. -/
theorem MarkovFreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : Subgroup (MarkovFreeTopologicalGroup X)) [BaireSpace G] :
    DiscreteTopology G :=
  discreteTopology_of_continuousMulEquiv_subgroup
    (FreeTopologicalGroup.topEquivMarkov X)
    (fun H _ ↦ FreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup Group.Variety.top X H) G

/-- **Corollary 5.5 (`\label{cor:FAB}`, for Markov free topological groups $F(X)$)**: every
$\varkappa$-Fréchet–Urysohn subgroup of `MarkovFreeTopologicalGroup X` is discrete for any Tychonoff
space `X`. -/
theorem MarkovFreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : Subgroup (MarkovFreeTopologicalGroup X)) [KappaFrechetUrysohnSpace G] :
    DiscreteTopology G :=
  discreteTopology_of_continuousMulEquiv_kfu_subgroup
    (FreeTopologicalGroup.topEquivMarkov X)
    (fun H _ ↦ FreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup
      Group.Variety.top X H) G

/-- **Corollary 5.5 (`\label{cor:FAB}`, for free abelian topological groups $A(X)$)**: every Baire
additive subgroup of `FreeAbelianTopologicalGroup X` is discrete for any Tychonoff space `X`. -/
theorem FreeAbelianTopologicalGroup.discreteTopology_of_baireSpace_subgroup
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : AddSubgroup (FreeAbelianTopologicalGroup X)) [BaireSpace G] :
    DiscreteTopology G := by
  let G_mul : Subgroup (Multiplicative (FreeAbelianTopologicalGroup X)) := G.toSubgroup
  have : BaireSpace G_mul := inferInstanceAs (BaireSpace G)
  have : DiscreteTopology G_mul :=
    discreteTopology_of_continuousMulEquiv_subgroup
      (FreeTopologicalGroup.abelianEquivFreeAbelian X)
      (fun H _ ↦ FreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup
        Group.Variety.abelian X H) G_mul
  exact inferInstanceAs (DiscreteTopology G_mul)

/-- **Corollary 5.5 (`\label{cor:FAB}`, for free abelian topological groups $A(X)$)**: every
$\varkappa$-Fréchet–Urysohn additive subgroup of `FreeAbelianTopologicalGroup X` is discrete for any
Tychonoff space `X`. -/
theorem FreeAbelianTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : AddSubgroup (FreeAbelianTopologicalGroup X)) [KappaFrechetUrysohnSpace G] :
    DiscreteTopology G := by
  let G_mul : Subgroup (Multiplicative (FreeAbelianTopologicalGroup X)) := G.toSubgroup
  have : KappaFrechetUrysohnSpace G_mul := inferInstanceAs (KappaFrechetUrysohnSpace G)
  have : DiscreteTopology G_mul :=
    discreteTopology_of_continuousMulEquiv_kfu_subgroup
      (FreeTopologicalGroup.abelianEquivFreeAbelian X)
      (fun H _ ↦ FreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup
        Group.Variety.abelian X H) G_mul
  exact inferInstanceAs (DiscreteTopology G_mul)

/-- **Corollary 5.5 (`\label{cor:FAB}`, for Boolean free topological groups $B(X)$)**: every Baire
subgroup of `BooleanFreeTopologicalGroup X` is discrete for any Tychonoff space `X`. -/
theorem BooleanFreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : Subgroup (BooleanFreeTopologicalGroup X)) [BaireSpace G] :
    DiscreteTopology G :=
  FreeTopologicalGroup.discreteTopology_of_baireSpace_subgroup (Group.Variety.exponent 2) X G

/-- **Corollary 5.5 (`\label{cor:FAB}`, for Boolean free topological groups $B(X)$)**: every
$\varkappa$-Fréchet–Urysohn subgroup of `BooleanFreeTopologicalGroup X` is discrete for any
Tychonoff space `X`. -/
theorem BooleanFreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup
    (X : Type u) [TopologicalSpace X] [T35Space X]
    (G : Subgroup (BooleanFreeTopologicalGroup X)) [KappaFrechetUrysohnSpace G] :
    DiscreteTopology G :=
  FreeTopologicalGroup.discreteTopology_of_kappaFrechetUrysohnSpace_subgroup
    (Group.Variety.exponent 2) X G

/-! ### Non-Vacuity and Sharpness Witnesses on the Unit Interval -/

section NonVacuityWitnesses

private lemma not_discreteTopology_unitInterval : ¬DiscreteTopology I := by
  intro hdisc
  have hclopen : IsClopen ({(0 : I)} : Set I) := ⟨isClosed_singleton, isOpen_discrete _⟩
  have huniv : ({(0 : I)} : Set I) = Set.univ := hclopen.eq_univ (Set.singleton_nonempty 0)
  have h1 : (1 : I) ∈ ({(0 : I)} : Set I) := huniv ▸ Set.mem_univ 1
  exact zero_ne_one (Set.mem_singleton_iff.mp h1).symm

/-- The free topological group $F^{\mathscr{V}}(\mathbb{I})$ on the closed unit interval
$\mathbb{I} = [0, 1]$ in any nontrivial variety `V` is not $\varkappa$-Fréchet–Urysohn
(witnessing joint non-vacuity and sharpness of Theorem 5.4 and Corollary 5.6). -/
theorem not_kappaFrechetUrysohnSpace_freeTopologicalGroup_unitInterval
    (V : Group.Variety) [IsNontrivialVariety V] :
    ¬KappaFrechetUrysohnSpace (FreeTopologicalGroup V I) := by
  intro hKFU
  have hdisc : DiscreteTopology I :=
    ((FreeTopologicalGroup.tfae_discreteTopology_kappaFrechetUrysohnSpace_baireSpace V I).out
      3 1).mp hKFU
  exact not_discreteTopology_unitInterval hdisc

/-- The free topological group $F^{\mathscr{V}}(\mathbb{I})$ on the closed unit interval
$\mathbb{I} = [0, 1]$ in any nontrivial variety `V` is not a Baire space
(witnessing joint non-vacuity and sharpness of Theorem 5.3 and Corollary 5.6). -/
theorem not_baireSpace_freeTopologicalGroup_unitInterval
    (V : Group.Variety) [IsNontrivialVariety V] :
    ¬BaireSpace (FreeTopologicalGroup V I) := by
  intro hBaire
  have hdisc : DiscreteTopology I :=
    ((FreeTopologicalGroup.tfae_discreteTopology_kappaFrechetUrysohnSpace_baireSpace V I).out
      4 1).mp hBaire
  exact not_discreteTopology_unitInterval hdisc

end NonVacuityWitnesses

/-! ### Section 6: Open Questions and Proved Implications -/

section OpenQuestions

/-- Every sequential topological space is countably tight (`TopologicalSpace.IsCountablyTight`). -/
theorem isCountablyTight_of_sequentialSpace (X : Type*) [TopologicalSpace X] [SequentialSpace X] :
    TopologicalSpace.IsCountablyTight X := by
  rw [TopologicalSpace.isCountablyTight_iff]
  intro A x hx
  let S : Set X := {y : X | ∃ B : Set X, B ⊆ A ∧ B.Countable ∧ y ∈ closure B}
  have hAS : A ⊆ S := fun y hy ↦
    ⟨{y}, Set.singleton_subset_iff.mpr hy, Set.countable_singleton y, subset_closure rfl⟩
  have hS_seq : IsSeqClosed S := by
    intro u y hu hconv
    choose B hBA hB_cnt hyB using hu
    refine ⟨⋃ n : ℕ, B n, Set.iUnion_subset hBA, Set.countable_iUnion hB_cnt, ?_⟩
    refine isClosed_closure.mem_of_tendsto hconv (Eventually.of_forall fun n ↦ ?_)
    exact closure_mono (Set.subset_iUnion B n) (hyB n)
  exact hS_seq.isClosed.closure_subset_iff.mpr hAS hx

/-- **Open Question 1**: Does every $\varkappa$-Fréchet–Urysohn topological group
contain a dense Fréchet–Urysohn subspace? -/
def Question1_DenseFrechetUrysohnOfKappaFrechetUrysohnGroup.{v} : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [KappaFrechetUrysohnSpace G],
    ∃ D : Set G, Dense D ∧ FrechetUrysohnSpace D

/-- **Open Question 2**: Does every compact topological group contain a dense
Fréchet–Urysohn subspace? -/
def Question2_DenseFrechetUrysohnOfCompactGroup.{v} : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G],
    ∃ D : Set G, Dense D ∧ FrechetUrysohnSpace D

/-- **Open Question 3 (`\label{q3}`, `[AT, Problem 4.1.1]`)**: Does every compact topological group
contain a dense countably tight subspace? -/
def Question3_DenseCountablyTightOfCompactGroup.{v} : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G],
    ∃ D : Set G, Dense D ∧ TopologicalSpace.IsCountablyTight D

/-- **Open Question 4 (`\label{q4}`, `[AT, Problem 4.1.2]`)**: Does every compact topological group
contain a dense sequential subspace? -/
def Question4_DenseSequentialOfCompactGroup.{v} : Prop :=
  ∀ (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G],
    ∃ D : Set G, Dense D ∧ SequentialSpace D

/-- A positive answer to Question 2 implies a positive answer to Question 4 (since every
Fréchet–Urysohn space is sequential). -/
theorem question2_implies_question4 :
    Question2_DenseFrechetUrysohnOfCompactGroup.{u} →
    Question4_DenseSequentialOfCompactGroup.{u} := by
  intro hQ2 G _ _ _ _
  obtain ⟨D, hD_dense, hD_fu⟩ := hQ2 G
  have : FrechetUrysohnSpace D := hD_fu
  exact ⟨D, hD_dense, inferInstance⟩

/-- A positive answer to Question 4 implies a positive answer to Question 3 (since every
sequential space is countably tight). -/
theorem question4_implies_question3 :
    Question4_DenseSequentialOfCompactGroup.{u} →
    Question3_DenseCountablyTightOfCompactGroup.{u} := by
  intro hQ4 G _ _ _ _
  obtain ⟨D, hD_dense, hD_seq⟩ := hQ4 G
  have : SequentialSpace D := hD_seq
  exact ⟨D, hD_dense, isCountablyTight_of_sequentialSpace D⟩

/-- A positive answer to Question 2 implies a positive answer to Question 3. -/
theorem question2_implies_question3 :
    Question2_DenseFrechetUrysohnOfCompactGroup.{u} →
    Question3_DenseCountablyTightOfCompactGroup.{u} :=
  question4_implies_question3 ∘ question2_implies_question4

end OpenQuestions

end Papers.arxiv_2610_07401
