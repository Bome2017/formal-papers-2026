module

public import Papers.arxiv_2605_09380.Adjunction
public import PaperLib.RingTheory.Artinian.ProjectiveFree
public import PaperLib.RingTheory.QuasiFrobenius.Nakayama

import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Stable Hom Spaces and Stable Bimodule Adjunction

This module formalizes the submodule $\mathrm{Hom}_R^{\mathrm{pr}}(U, V)$ of $R$-linear maps
factoring through projective modules, the stable Hom quotient
$\underline{\mathrm{Hom}}_R(U, V) = \mathrm{Hom}_R(U, V) / \mathrm{Hom}_R^{\mathrm{pr}}(U, V)$,
invariance of $\underline{\mathrm{Hom}}_R$ under projective direct summands, vanishing of
$\mathrm{Hom}_R^{\mathrm{pr}}$ between simple and projective-free modules over Artinian and
quasi-Frobenius rings (`[Lin18, Corollary 4.13.4]`), and the stable bimodule adjunction
$\underline{\mathrm{Hom}}_A(U, V \otimes_B M^*) \simeq_k
\underline{\mathrm{Hom}}_B(U \otimes_A M, V)$ (`Lin18`, Proposition 2.15.5).

## Main declarations

- `Papers.arxiv_2605_09380.projFactoringHom`: $k$-submodule of $R$-linear maps factoring through
  a projective $R$-module.
- `Papers.arxiv_2605_09380.StableHom`: stable Hom space
  $\underline{\mathrm{Hom}}_R(U, V) = \mathrm{Hom}_R(U, V) / \mathrm{Hom}_R^{\mathrm{pr}}(U, V)$.
- `Papers.arxiv_2605_09380.stableHomProdRightEquiv` and
  `Papers.arxiv_2605_09380.stableHomProdLeftEquiv`: invariance of `StableHom` under projective
  direct summands.
- `Papers.arxiv_2605_09380.homEquivStableHomOfIsSimpleRight`: over a left Artinian ring,
  $\mathrm{Hom}_R(W, T) \simeq_k \underline{\mathrm{Hom}}_R(W, T)$ when $W$ is projective-free
  and $T$ is simple.
- `Papers.arxiv_2605_09380.homEquivStableHomOfIsSimpleLeft`: over a quasi-Frobenius ring,
  $\mathrm{Hom}_R(S, W) \simeq_k \underline{\mathrm{Hom}}_R(S, W)$ when $S$ is simple and $W$ is
  projective-free.
- `Papers.arxiv_2605_09380.symmetricBimoduleStableHomEquiv`: stable bimodule adjunction
  $\underline{\mathrm{Hom}}_A(U, V \otimes_B M^*) \simeq_k
  \underline{\mathrm{Hom}}_B(U \otimes_A M, V)$.

## Source correspondence

- `Robinson-Benson-Webb-arXiv.tex`, Notation 1.4 (`Notation`,
  lines 382--385, citing `[Lin18, 4.13]`) and Section 2, Equation `(3)` (`\label{adjoint3}`,
  lines 418--434, citing `[Lin18, Corollary 4.13.4]` and `[Lin18, Proposition 2.15.5]`).
-/

public section

namespace Papers.arxiv_2605_09380

open MulOpposite TauCeti

open scoped Papers.arxiv_2605_09380

universe u v v₁ v₂ w u₁ u₂ u₃

/-! ### Projectively Factoring Maps and Stable Hom -/

section StableHomDefs

variable (k : Type u) [CommRing k] (R : Type v) [Ring R]
  (U : Type u₁) [AddCommGroup U] [Module R U]
  (V : Type u₂) [AddCommGroup V] [Module k V] [Module R V] [SMulCommClass R k V]

/-- The $k$-submodule $\mathrm{Hom}_R^{\mathrm{pr}}(U, V) \subseteq \mathrm{Hom}_R(U, V)$ of
$R$-linear maps that factor through a projective $R$-module (equivalently, through the free
module $V \to_0 R$). -/
def projFactoringHom : Submodule k (U →ₗ[R] V) where
  carrier := {f | ∃ g : U →ₗ[R] (V →₀ R), (Finsupp.linearCombination R id) ∘ₗ g = f}
  zero_mem' := ⟨0, LinearMap.comp_zero _⟩
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    exact ⟨g₁ + g₂, LinearMap.comp_add _ _ _⟩
  smul_mem' := by
    rintro c f ⟨g, rfl⟩
    refine ⟨
      { toFun := fun u ↦ (g u).mapDomain (fun v : V ↦ c • v)
        map_add' := fun u₁ u₂ ↦ by rw [map_add, Finsupp.mapDomain_add]
        map_smul' := fun r u ↦ by rw [RingHom.id_apply, g.map_smul, Finsupp.mapDomain_smul] }, ?_⟩
    ext u
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      Finsupp.linearCombination_apply, LinearMap.smul_apply, Finsupp.smul_sum]
    rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_smul])]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [smul_comm]

/-- The stable Hom space
$\underline{\mathrm{Hom}}_R(U, V) = \mathrm{Hom}_R(U, V) / \mathrm{Hom}_R^{\mathrm{pr}}(U, V)$. -/
abbrev StableHom : Type _ := (U →ₗ[R] V) ⧸ projFactoringHom k R U V

variable {k R U V}

/-- Defining characterization of `projFactoringHom`. -/
theorem mem_projFactoringHom_iff (f : U →ₗ[R] V) :
    f ∈ projFactoringHom k R U V ↔
      ∃ g : U →ₗ[R] (V →₀ R), (Finsupp.linearCombination R id) ∘ₗ g = f :=
  Iff.rfl

/-- Any $R$-linear map factoring through an arbitrary projective $R$-module $P$ belongs to
`projFactoringHom`. -/
theorem mem_projFactoringHom_of_projective {P : Type w} [AddCommGroup P] [Module R P]
    [Module.Projective R P] (g : U →ₗ[R] P) (h : P →ₗ[R] V) :
    h ∘ₗ g ∈ projFactoringHom k R U V := by
  have hp : Function.Surjective (Finsupp.linearCombination R (id : V → V)) := fun v ↦
    ⟨Finsupp.single v 1, by simp⟩
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property (Finsupp.linearCombination R id) h hp
  refine ⟨h' ∘ₗ g, ?_⟩
  rw [← LinearMap.comp_assoc, hh']

/-- Characterization of `projFactoringHom` in terms of factoring through a projective module. -/
theorem mem_projFactoringHom_iff_exists_projective (f : U →ₗ[R] V) :
    f ∈ projFactoringHom k R U V ↔
      ∃ (P : Type (max u₂ v)) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Projective R P)
        (g : U →ₗ[R] P) (h : P →ₗ[R] V), h ∘ₗ g = f := by
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨V →₀ R, inferInstance, inferInstance, inferInstance, g,
      Finsupp.linearCombination R id, hg⟩, ?_⟩
  rintro ⟨P, _, _, _, g, h, rfl⟩
  exact mem_projFactoringHom_of_projective g h

/-- Precomposing a projectively factoring map with any $R$-linear map remains projectively
factoring. -/
theorem projFactoringHom_comp_left {U' : Type u₃} [AddCommGroup U'] [Module R U']
    {f : U →ₗ[R] V} (hf : f ∈ projFactoringHom k R U V)
    (α : U' →ₗ[R] U) :
    f ∘ₗ α ∈ projFactoringHom k R U' V := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨g ∘ₗ α, ?_⟩
  ext u'
  rfl

/-- Postcomposing a projectively factoring map with any $R$-linear map remains projectively
factoring. -/
theorem projFactoringHom_comp_right {V' : Type u₃} [AddCommGroup V'] [Module k V'] [Module R V']
    [SMulCommClass R k V'] {f : U →ₗ[R] V} (hf : f ∈ projFactoringHom k R U V)
    (β : V →ₗ[R] V') :
    β ∘ₗ f ∈ projFactoringHom k R U V' := by
  obtain ⟨g, rfl⟩ := hf
  rw [← LinearMap.comp_assoc]
  exact mem_projFactoringHom_of_projective g (β ∘ₗ Finsupp.linearCombination R id)

variable (k R U V) in
/-- Quotient map $\mathrm{Hom}_R(U, V) \to_k \underline{\mathrm{Hom}}_R(U, V)$. -/
def stableHomMk : (U →ₗ[R] V) →ₗ[k] StableHom k R U V :=
  (projFactoringHom k R U V).mkQ

/-- Two maps have the same image in `StableHom` iff their difference factors through a
projective module. -/
theorem stableHomMk_eq_iff (f g : U →ₗ[R] V) :
    stableHomMk k R U V f = stableHomMk k R U V g ↔ f - g ∈ projFactoringHom k R U V :=
  Submodule.Quotient.eq _

/-- Adding a projective direct summand on the right does not change `StableHom`. -/
def stableHomProdRightEquiv (W : Type u₂) [AddCommGroup W] [Module k W] [Module R W]
    [SMulCommClass R k W] (P : Type u₃) [AddCommGroup P] [Module k P] [Module R P]
    [SMulCommClass R k P] [Module.Projective R P] :
    StableHom k R U (W × P) ≃ₗ[k] StableHom k R U W :=
  LinearEquiv.ofLinearMap
    ((projFactoringHom k R U (W × P)).liftQ
      ((stableHomMk k R U W).comp
        ({ toFun := fun f ↦ (LinearMap.fst R W P).comp f
           map_add' := fun _ _ ↦ LinearMap.comp_add _ _ _
           map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl } :
          (U →ₗ[R] W × P) →ₗ[k] (U →ₗ[R] W)))
      (fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, stableHomMk, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact projFactoringHom_comp_right hf (LinearMap.fst R W P)))
    ((projFactoringHom k R U W).liftQ
      ((stableHomMk k R U (W × P)).comp
        ({ toFun := fun f ↦ (LinearMap.inl R W P).comp f
           map_add' := fun _ _ ↦ LinearMap.comp_add _ _ _
           map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp } :
          (U →ₗ[R] W) →ₗ[k] (U →ₗ[R] W × P)))
      (fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, stableHomMk, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact projFactoringHom_comp_right hf (LinearMap.inl R W P)))
    (by
      ext f
      change stableHomMk k R U W ((LinearMap.fst R W P).comp ((LinearMap.inl R W P).comp f)) =
        stableHomMk k R U W f
      congr 1)
    (by
      ext f
      change stableHomMk k R U (W × P) ((LinearMap.inl R W P).comp ((LinearMap.fst R W P).comp f)) =
        stableHomMk k R U (W × P) f
      rw [stableHomMk_eq_iff]
      have hdiff :
          (LinearMap.inl R W P).comp ((LinearMap.fst R W P).comp f) - f =
            (-LinearMap.inr R W P) ∘ₗ ((LinearMap.snd R W P).comp f) := by
        ext u <;> simp [sub_eq_add_neg]
      rw [hdiff]
      exact mem_projFactoringHom_of_projective _ _)

/-- Adding a projective direct summand on the left does not change `StableHom`. -/
def stableHomProdLeftEquiv (W : Type u₁) [AddCommGroup W] [Module R W]
    (P : Type u₃) [AddCommGroup P] [Module R P]
    [Module.Projective R P] :
    StableHom k R (W × P) V ≃ₗ[k] StableHom k R W V :=
  LinearEquiv.ofLinearMap
    ((projFactoringHom k R (W × P) V).liftQ
      ((stableHomMk k R W V).comp
        ({ toFun := fun f ↦ f.comp (LinearMap.inl R W P)
           map_add' := fun _ _ ↦ LinearMap.add_comp _ _ _
           map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl } :
          (W × P →ₗ[R] V) →ₗ[k] (W →ₗ[R] V)))
      (fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, stableHomMk, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact projFactoringHom_comp_left hf (LinearMap.inl R W P)))
    ((projFactoringHom k R W V).liftQ
      ((stableHomMk k R (W × P) V).comp
        ({ toFun := fun f ↦ f.comp (LinearMap.fst R W P)
           map_add' := fun _ _ ↦ LinearMap.add_comp _ _ _
           map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl } :
          (W →ₗ[R] V) →ₗ[k] (W × P →ₗ[R] V)))
      (fun f hf ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, stableHomMk, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact projFactoringHom_comp_left hf (LinearMap.fst R W P)))
    (by
      ext f
      change stableHomMk k R W V (f.comp ((LinearMap.fst R W P).comp (LinearMap.inl R W P))) =
        stableHomMk k R W V f
      congr 1)
    (by
      ext f
      change stableHomMk k R (W × P) V (f.comp ((LinearMap.inl R W P).comp (LinearMap.fst R W P))) =
        stableHomMk k R (W × P) V f
      rw [stableHomMk_eq_iff]
      have hdiff :
          f.comp ((LinearMap.inl R W P).comp (LinearMap.fst R W P)) - f =
            (f ∘ₗ (-LinearMap.inr R W P)) ∘ₗ LinearMap.snd R W P := by
        ext w <;> simp [sub_eq_add_neg, show f (0, 0) = 0 from f.map_zero]
      rw [hdiff]
      exact mem_projFactoringHom_of_projective _ _)

end StableHomDefs

/-! ### Vanishing of Projectively Factoring Maps for Simple Modules -/

section SimpleVanishing

variable {k : Type u} [CommRing k] {R : Type v} [Ring R]

private lemma exists_fin_proj_witness {U : Type u₁} {V : Type u₂}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module k V] [Module R V]
    [SMulCommClass R k V] {f : U →ₗ[R] V} (hf : f ∈ projFactoringHom k R U V)
    (u₀ : U) :
    ∃ (n : ℕ) (g' : U →ₗ[R] (Fin n → R)) (h' : (Fin n → R) →ₗ[R] V), h' (g' u₀) = f u₀ := by
  classical
  obtain ⟨g, rfl⟩ := hf
  let s : Finset V := (g u₀).support
  let e : s ≃ Fin s.card := (Fintype.equivFin s).trans (finCongr (Fintype.card_coe s))
  let π : (V →₀ R) →ₗ[R] (Fin s.card → R) :=
    { toFun := fun x i ↦ x (e.symm i).1
      map_add' := fun x y ↦ funext fun i ↦ Finsupp.add_apply x y _
      map_smul' := fun r x ↦ funext fun i ↦ Finsupp.smul_apply r x _ }
  let ι : (Fin s.card → R) →ₗ[R] (V →₀ R) :=
    { toFun := fun c ↦ ∑ i : Fin s.card, Finsupp.single (e.symm i).1 (c i)
      map_add' := fun c d ↦ by
        simp only [Pi.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.smul_single, smul_eq_mul] }
  have hιπ : ι (π (g u₀)) = g u₀ := by
    ext v
    change (Finsupp.applyAddHom v)
      (∑ x : Fin s.card, Finsupp.single (e.symm x).1 (g u₀ (e.symm x).1)) = g u₀ v
    rw [map_sum]
    simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply]
    by_cases hv : v ∈ s
    · rw [Finset.sum_eq_single (e ⟨v, hv⟩)]
      · simp
      · intro i _ hi
        have hne : (e.symm i).1 ≠ v := fun h ↦ hi (by
          apply e.symm.injective
          exact Subtype.ext (h.trans (congrArg Subtype.val (e.symm_apply_apply ⟨v, hv⟩).symm)))
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · have h0 : g u₀ v = 0 := Finsupp.notMem_support_iff.mp hv
      rw [h0, Finset.sum_eq_zero]
      intro i _
      have hne : (e.symm i).1 ≠ v := fun h ↦ hv (h ▸ (e.symm i).2)
      simp [hne]
  refine ⟨s.card, π ∘ₗ g, (Finsupp.linearCombination R id) ∘ₗ ι, ?_⟩
  simp only [LinearMap.comp_apply, hιπ]

omit [CommRing k] in
private lemma exists_indecomposable_proj_summand [IsArtinianRing R]
    {U : Type u₁} {V : Type u₂} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    {n : ℕ} (g' : U →ₗ[R] (Fin n → R)) (h' : (Fin n → R) →ₗ[R] V) {u₀ : U}
    (hne : h' (g' u₀) ≠ 0) :
    ∃ (Q : Submodule R (Fin n → R)) (rQ : (Fin n → R) →ₗ[R] ↥Q),
      TauCeti.IsIndecomposableModule R ↥Q ∧
        Module.Projective R ↥Q ∧
        rQ ∘ₗ Q.subtype = LinearMap.id ∧
        (h' ∘ₗ Q.subtype) (rQ (g' u₀)) ≠ 0 := by
  classical
  let P := Fin n → R
  obtain ⟨s, hs, hsi, hsup⟩ :=
    TauCeti.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := R) (⊤ : Submodule R P)
  have hInt : DirectSum.IsInternal (fun Q : ↥s ↦ (Q : Submodule R P)) :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨hsi.independent, by simpa only [Finset.sup_eq_iSup, iSup_subtype, id_eq] using hsup⟩
  let eInt : DirectSum ↥s (fun Q : ↥s ↦ ↥(Q : Submodule R P)) ≃ₗ[R] P :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun Q : ↥s ↦ (Q : Submodule R P)) hInt
  let proj :=
    (DirectSum.linearEquivFunOnFintype R ↥s (fun Q : ↥s ↦ ↥(Q : Submodule R P))).toLinearMap ∘ₗ
      eInt.symm.toLinearMap
  have hsum_proj : ∑ Q : ↥s, (proj (g' u₀) Q : P) = g' u₀ := by
    set z := eInt.symm (g' u₀)
    have hz : DirectSum.coeLinearMap (fun Q : ↥s ↦ (Q : Submodule R P)) z = g' u₀ :=
      eInt.apply_symm_apply (g' u₀)
    change ∑ Q : ↥s, (z Q : P) = g' u₀
    rw [← hz, DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun Q _ hQ ↦ by
      simp [DFinsupp.notMem_support_iff.mp hQ])).symm
  have hex : ∃ Q : s, (h' ∘ₗ Q.1.subtype) (proj (g' u₀) Q) ≠ 0 := by
    by_contra hall; push Not at hall
    have hsum : h' (g' u₀) = 0 := by
      calc h' (g' u₀) = h' (∑ Q : s, (proj (g' u₀) Q : P)) := by rw [hsum_proj]
        _ = ∑ Q : s, (h' ∘ₗ Q.1.subtype) (proj (g' u₀) Q) := map_sum h' _ _
        _ = 0 := Finset.sum_eq_zero fun Q _ ↦ hall Q
    exact hne hsum
  obtain ⟨Q, hQne⟩ := hex
  let C : Submodule R P := (s.erase Q.1).sup id
  have hc : IsCompl Q.1 C := hsi.isCompl_sup_erase hsup Q.2
  let rQ : P →ₗ[R] ↥Q.1 :=
    (LinearMap.fst R ↥Q.1 ↥C).comp (Submodule.prodEquivOfIsCompl Q.1 C hc).symm.toLinearMap
  have hrQ_id : rQ ∘ₗ Q.1.subtype = LinearMap.id := by
    ext x
    simp [rQ]
  have hrQ_zero : ∀ y ∈ C, rQ y = 0 := fun y hy ↦ by
    let yc : ↥C := ⟨y, hy⟩
    have h1 : (Submodule.prodEquivOfIsCompl Q.1 C hc).symm y = (0, yc) := by
      have h0 : (Submodule.prodEquivOfIsCompl Q.1 C hc) (0, yc) = y := zero_add y
      rw [← h0]
      exact (Submodule.prodEquivOfIsCompl Q.1 C hc).symm_apply_apply (0, yc)
    change (LinearMap.fst R ↥Q.1 ↥C) ((Submodule.prodEquivOfIsCompl Q.1 C hc).symm y) = 0
    rw [h1]
    rfl
  have hproj_eq : rQ (g' u₀) = proj (g' u₀) Q := by
    calc rQ (g' u₀) = rQ (∑ Q' : s, (proj (g' u₀) Q' : P)) := by rw [hsum_proj]
      _ = ∑ Q' : s, rQ (proj (g' u₀) Q' : P) := map_sum rQ _ _
      _ = proj (g' u₀) Q := by
        rw [Finset.sum_eq_single Q]
        · exact LinearMap.congr_fun hrQ_id _
        · intro Q' _ hne'
          have hle : Q'.1 ≤ (s.erase Q.1).sup id :=
            Finset.le_sup (f := id) (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hne', Q'.2⟩)
          exact hrQ_zero _ (hle (proj (g' u₀) Q').2)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
  refine ⟨Q.1, rQ, hs Q.1 Q.2, Module.Projective.of_split Q.1.subtype rQ hrQ_id, hrQ_id, ?_⟩
  rw [hproj_eq]
  exact hQne

/-- **Vanishing on the Right** (`[Lin18, Corollary 4.13.4]`): over a left Artinian ring $R$, no
nonzero $R$-linear map from a projective-free module $W$ to a simple module $T$ factors through
a projective module. -/
theorem projFactoringHom_eq_bot_of_isSimpleRight [IsArtinianRing R]
    {W : Type u₁} [AddCommGroup W] [Module R W]
    {T : Type u₂} [AddCommGroup T] [Module k T] [Module R T] [SMulCommClass R k T]
    [IsSimpleModule R T] (hW : Module.IsProjectiveFree R W) :
    projFactoringHom k R W T = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hne
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : W, f w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
  obtain ⟨n, g', h', hval⟩ := exists_fin_proj_witness hf w₀
  obtain ⟨Q, rQ, hQ_ind, hQ_proj, hrQ_id, hQne⟩ :=
    exists_indecomposable_proj_summand g' h' (hval.symm ▸ hw₀)
  have := hQ_proj
  have := IsSimpleModule.nontrivial R T
  have hQ_fin : Module.Finite R ↥Q := Module.Finite.of_surjective rQ
    (Function.RightInverse.surjective fun x ↦ DFunLike.congr_fun hrQ_id x)
  have hQ_fl : IsFiniteLength R ↥Q := isFiniteLength_of_finite R ↥Q
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hQ_fl
  have := hQ_ind.isSimpleModule_quotient_jacobson_smul_top hQ_fl
  have hQ_T_ne : (h' ∘ₗ Q.subtype) ≠ 0 := fun h0 ↦ hQne (LinearMap.congr_fun h0 _)
  have hQ_T_surj : Function.Surjective (h' ∘ₗ Q.subtype) :=
    LinearMap.range_eq_top.mp ((eq_bot_or_eq_top (LinearMap.range (h' ∘ₗ Q.subtype))).resolve_left
      (by rw [LinearMap.range_eq_bot]; exact hQ_T_ne))
  have hcov : TauCeti.IsProjectiveCover (h' ∘ₗ Q.subtype) :=
    TauCeti.isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top hQ_T_surj
  have hcomp_ne : ((h' ∘ₗ Q.subtype) ∘ₗ (rQ ∘ₗ g')) ≠ 0 := fun h0 ↦
    hQne (LinearMap.congr_fun h0 w₀)
  have hcomp_surj : Function.Surjective ((h' ∘ₗ Q.subtype) ∘ₗ (rQ ∘ₗ g')) :=
    LinearMap.range_eq_top.mp
      ((eq_bot_or_eq_top (LinearMap.range ((h' ∘ₗ Q.subtype) ∘ₗ (rQ ∘ₗ g')))).resolve_left
        (by rw [LinearMap.range_eq_bot]; exact hcomp_ne))
  have hsurj : Function.Surjective (rQ ∘ₗ g') :=
    hcov.isSuperfluous_ker.surjective_of_surjective_comp hcomp_surj
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (rQ ∘ₗ g') LinearMap.id hsurj
  have hsub : Subsingleton ↥Q := hW.subsingleton_of_split hsec
  exact hQne (by rw [hsub.elim (rQ (g' w₀)) 0, map_zero])

/-- **Vanishing on the Left** (`[Lin18, Corollary 4.13.4]`): over a quasi-Frobenius ring $R$, no
nonzero $R$-linear map from a simple module $S$ to a projective-free module $W$ factors through a
projective module. -/
theorem projFactoringHom_eq_bot_of_isSimpleLeft [Ring.IsQuasiFrobenius R]
    {S : Type u₁} [AddCommGroup S] [Module R S]
    {W : Type u₂} [AddCommGroup W] [Module k W] [Module R W] [SMulCommClass R k W]
    [IsSimpleModule R S] (hW : Module.IsProjectiveFree R W) :
    projFactoringHom k R S W = ⊥ := by
  have : IsArtinianRing R := Ring.IsQuasiFrobenius.isArtinianRing
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra hne
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, f s₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
  obtain ⟨n, g', h', hval⟩ := exists_fin_proj_witness hf s₀
  obtain ⟨Q, rQ, hQ_ind, hQ_proj, hrQ_id, hQne⟩ :=
    exists_indecomposable_proj_summand g' h' (hval.symm ▸ hs₀)
  have := hQ_proj
  obtain ⟨e, he, ⟨φQ⟩⟩ :=
    Ring.exists_isPrimitiveIdempotent_linearEquiv_of_projective_of_isIndecomposableModule hQ_ind
  have hQ_baer : Module.Baer R ↥Q :=
    (Module.Baer.of_injective he.isIdempotentElem.moduleInjective_span_singleton).of_equiv φQ.symm
  have : Module.Injective R ↥Q := hQ_baer.injective
  let hQ : ↥Q →ₗ[R] W := h' ∘ₗ Q.subtype
  let gQ : S →ₗ[R] ↥Q := rQ ∘ₗ g'
  have hgQ_ne : gQ ≠ 0 := fun h0 ↦ hQne (by
    change hQ (gQ s₀) = 0
    rw [h0, LinearMap.zero_apply, map_zero])
  have hgQ_ker : LinearMap.ker gQ = ⊥ :=
    (eq_bot_or_eq_top (LinearMap.ker gQ)).resolve_right (LinearMap.ker_eq_top.not.mpr hgQ_ne)
  have hgQ_inj : Function.Injective gQ := LinearMap.ker_eq_bot.mp hgQ_ker
  have hhQ_ker : LinearMap.ker hQ = ⊥ := by
    by_contra hker_ne
    have hess : TauCeti.IsEssential (LinearMap.ker hQ) :=
      hQ_ind.isEssential_of_ne_bot hker_ne
    have hrange_ne : LinearMap.range gQ ≠ ⊥ :=
      fun h0 ↦ hgQ_ne (LinearMap.range_eq_bot.mp h0)
    have hinf_ne : LinearMap.range gQ ⊓ LinearMap.ker hQ ≠ ⊥ :=
      fun h0 ↦ hrange_ne (TauCeti.isEssential_iff.mp hess _ (by rw [inf_comm]; exact h0))
    have hsimple_range : IsSimpleModule R (LinearMap.range gQ) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective gQ hgQ_inj).symm
    have hatom : IsAtom (LinearMap.range gQ) := isSimpleModule_iff_isAtom.mp hsimple_range
    have hle : LinearMap.range gQ ≤ LinearMap.ker hQ :=
      inf_eq_left.mp ((hatom.le_iff.mp inf_le_left).resolve_left hinf_ne)
    exact hQne (LinearMap.mem_ker.mp (hle ⟨s₀, rfl⟩))
  obtain ⟨ret, hret_id⟩ :=
    hQ_baer.extension_property hQ (LinearMap.ker_eq_bot.mp hhQ_ker) LinearMap.id
  have hsub : Subsingleton ↥Q := hW.subsingleton_of_split hret_id
  exact hQne (by
    change hQ (gQ s₀) = 0
    rw [hsub.elim (gQ s₀) 0, map_zero])

/-- Over a left Artinian $k$-algebra $R$,
$\mathrm{Hom}_R(W, T) \simeq_k \underline{\mathrm{Hom}}_R(W, T)$ when $W$ is projective-free and
$T$ is simple (`[Lin18, Corollary 4.13.4]`). -/
def homEquivStableHomOfIsSimpleRight [IsArtinianRing R]
    (W : Type u₁) [AddCommGroup W] [Module R W]
    (T : Type u₂) [AddCommGroup T] [Module k T] [Module R T] [SMulCommClass R k T]
    [IsSimpleModule R T] (hW : Module.IsProjectiveFree R W) :
    (W →ₗ[R] T) ≃ₗ[k] StableHom k R W T :=
  (Submodule.quotEquivOfEqBot _ (projFactoringHom_eq_bot_of_isSimpleRight hW)).symm

/-- Over a quasi-Frobenius $k$-algebra $R$,
$\mathrm{Hom}_R(S, W) \simeq_k \underline{\mathrm{Hom}}_R(S, W)$ when $S$ is simple and $W$ is
projective-free (`[Lin18, Corollary 4.13.4]`). -/
def homEquivStableHomOfIsSimpleLeft [Ring.IsQuasiFrobenius R]
    (S : Type u₁) [AddCommGroup S] [Module R S]
    (W : Type u₂) [AddCommGroup W] [Module k W] [Module R W] [SMulCommClass R k W]
    [IsSimpleModule R S] (hW : Module.IsProjectiveFree R W) :
    (S →ₗ[R] W) ≃ₗ[k] StableHom k R S W :=
  (Submodule.quotEquivOfEqBot _ (projFactoringHom_eq_bot_of_isSimpleLeft hW)).symm

end SimpleVanishing

/-! ### Stable Bimodule Tensor–Hom Adjunction -/

section StableAdjunction

variable {k : Type u} [Field k]
  {A : Type v₁} [Ring A] [Algebra k A] [FiniteDimensional k A]
  {B : Type v₂} [Ring B] [Algebra k B] [FiniteDimensional k B]
  {M : Type w} [AddCommGroup M] [Module k M] [Module A M] [Module Bᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]

section

attribute [local instance] tensorBimoduleRightModule tensorBimoduleDualRightModule
  tensorBimoduleDualRightIsScalarTower smulCommClassOpRightOfIsScalarTower
  BalancedTensorProduct.rightSMulCommClass BalancedTensorProduct.rightIsScalarTower

private noncomputable def balancedTensorRightBilin
    {P : Type u₁} [AddCommGroup P] [Module k P] [Module Aᵐᵒᵖ P] [IsScalarTower k Aᵐᵒᵖ P]
    (s : P →ₗ[Aᵐᵒᵖ] (P →₀ Aᵐᵒᵖ)) :
    P →ₗ[k] M →ₗ[k] (P →₀ M) where
  toFun p :=
    { toFun := fun m ↦ (s p).mapRange (fun a ↦ a.unop • m) (by simp)
      map_add' := fun m₁ m₂ ↦ by
        ext q
        simp only [Finsupp.mapRange_apply, smul_add, Finsupp.add_apply]
      map_smul' := fun c m ↦ by
        ext q
        simp only [Finsupp.mapRange_apply, RingHom.id_apply, Finsupp.smul_apply]
        exact smul_comm (s p q).unop c m }
  map_add' p₁ p₂ := LinearMap.ext fun m ↦ by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, Finsupp.add_apply,
      Finsupp.mapRange_apply, unop_add, add_smul, LinearMap.add_apply]
  map_smul' c p := LinearMap.ext fun m ↦ by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, s.map_smul_of_tower, Finsupp.smul_apply,
      Finsupp.mapRange_apply, RingHom.id_apply, LinearMap.smul_apply]
    exact smul_assoc c (s p q).unop m

private noncomputable def balancedTensorRightInc
    {P : Type u₁} [AddCommGroup P] [Module k P] [Module Aᵐᵒᵖ P] [IsScalarTower k Aᵐᵒᵖ P]
    (s : P →ₗ[Aᵐᵒᵖ] (P →₀ Aᵐᵒᵖ)) :
    BalancedTensorProduct k A P M →ₗ[Bᵐᵒᵖ] (P →₀ M) where
  toFun := BalancedTensorProduct.lift (balancedTensorRightBilin s)
    (fun a p m ↦ by
      ext q
      simp only [balancedTensorRightBilin, LinearMap.coe_mk, AddHom.coe_mk,
        Finsupp.mapRange_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, unop_mul,
        unop_op, mul_smul])
  map_add' x y := map_add _ x y
  map_smul' b x := by
    rw [RingHom.id_apply]
    induction x using BalancedTensorProduct.induction_on with
    | ht p m =>
      ext q
      have hsmul : b • BalancedTensorProduct.tmul k A p m =
          BalancedTensorProduct.tmul k A p (b • m) :=
        BalancedTensorProduct.smul_tmul_right (k := k) (A := A) Bᵐᵒᵖ b p m
      rw [hsmul, BalancedTensorProduct.lift_tmul, Finsupp.smul_apply,
        BalancedTensorProduct.lift_tmul]
      simp only [balancedTensorRightBilin, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.mapRange_apply]
      exact smul_comm (s p q).unop b m
    | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

private def balancedTensorRightRet
    {P : Type u₁} [AddCommGroup P] [Module k P] [Module Aᵐᵒᵖ P] :
    (P →₀ M) →ₗ[Bᵐᵒᵖ] BalancedTensorProduct k A P M where
  toFun f := f.sum fun p m ↦ BalancedTensorProduct.tmul k A p m
  map_add' f g := by
    classical
    exact Finsupp.sum_add_index
      (fun p _ ↦ BalancedTensorProduct.tmul_zero k A p)
      (fun p _ y₁ y₂ ↦ BalancedTensorProduct.tmul_add k A p y₁ y₂)
  map_smul' b f := by
    classical
    rw [RingHom.id_apply,
      Finsupp.sum_of_support_subset (b • f) Finsupp.support_smul _
        (fun p _ ↦ BalancedTensorProduct.tmul_zero k A p),
      Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finsupp.smul_apply]
    exact (BalancedTensorProduct.smul_tmul_right (k := k) (A := A) Bᵐᵒᵖ b p (f p)).symm

private lemma projective_finsupp_of_projective
    {R : Type v} [Ring R] (ι : Type u₁) {N : Type w} [AddCommGroup N] [Module R N]
    [Module.Projective R N] :
    Module.Projective R (ι →₀ N) := by
  classical
  obtain ⟨s, hs⟩ := (Module.projective_def (R := R) (P := N)).mp inferInstance
  let inc : (ι →₀ N) →ₗ[R] ((ι × N) →₀ R) :=
    { toFun f := f.sum fun i n ↦ (s n).mapDomain (fun n' ↦ (i, n'))
      map_add' f g := Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ n₁ n₂ ↦ by
        rw [map_add, Finsupp.mapDomain_add])
      map_smul' r f := by
        rw [RingHom.id_apply,
          Finsupp.sum_of_support_subset (r • f) Finsupp.support_smul _ (fun _ _ ↦ by simp),
          Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finsupp.smul_apply, map_smul, Finsupp.mapDomain_smul] }
  let ret : ((ι × N) →₀ R) →ₗ[R] (ι →₀ N) :=
    { toFun g := g.sum fun p r ↦ Finsupp.single p.1 (r • p.2)
      map_add' g₁ g₂ := Finsupp.sum_add_index (fun _ _ ↦ by simp) (fun _ _ r₁ r₂ ↦ by
        rw [add_smul, Finsupp.single_add])
      map_smul' r g := by
        rw [RingHom.id_apply,
          Finsupp.sum_of_support_subset (r • g) Finsupp.support_smul _ (fun _ _ ↦ by simp),
          Finsupp.sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finsupp.smul_apply, smul_eq_mul, mul_smul, Finsupp.smul_single] }
  have hri : ret ∘ₗ inc = LinearMap.id := by
    refine LinearMap.ext fun f ↦ Finsupp.ext fun i ↦ ?_
    simp only [LinearMap.comp_apply, inc, ret, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.id_apply]
    rw [Finsupp.sum_apply, Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ r₁ r₂ ↦ by
      rw [add_smul, Finsupp.single_add, Finsupp.add_apply])]
    rw [Finsupp.sum_of_support_subset f (Finset.subset_union_left (s₂ := {i})) _
      (fun j _ ↦ by simp)]
    rw [Finset.sum_eq_single i]
    · rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ r₁ r₂ ↦ by
        rw [add_smul, Finsupp.single_add, Finsupp.add_apply])]
      simp only [Finsupp.single_apply, ↓reduceIte]
      have hlin : (Finsupp.linearCombination R id) (s (f i)) = f i := hs (f i)
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
      rw [Finsupp.sum]
      exact hlin
    · intro j _ hji
      rw [Finsupp.sum_mapDomain_index (fun _ ↦ by simp) (fun _ r₁ r₂ ↦ by
        rw [add_smul, Finsupp.single_add, Finsupp.add_apply])]
      rw [Finsupp.sum, Finset.sum_eq_zero]
      intro n' _
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self i)) hi
  exact Module.Projective.of_split inc ret hri

omit [FiniteDimensional k A] [FiniteDimensional k B] in
private lemma projective_balancedTensorProduct_right
    {P : Type u₁} [AddCommGroup P] [Module k P] [Module Aᵐᵒᵖ P] [IsScalarTower k Aᵐᵒᵖ P]
    [Module.Projective Aᵐᵒᵖ P] [Module.Projective Bᵐᵒᵖ M] :
    Module.Projective Bᵐᵒᵖ (BalancedTensorProduct k A P M) := by
  classical
  have : Module.Projective Bᵐᵒᵖ (P →₀ M) := projective_finsupp_of_projective P
  obtain ⟨s, hs⟩ := (Module.projective_def (R := Aᵐᵒᵖ) (P := P)).mp inferInstance
  have hri : balancedTensorRightRet (k := k) (A := A) (B := B) (M := M) ∘ₗ
      balancedTensorRightInc s = LinearMap.id := by
    ext x
    induction x using BalancedTensorProduct.induction_on with
    | ht p m =>
      simp only [LinearMap.comp_apply, balancedTensorRightInc, balancedTensorRightRet,
        balancedTensorRightBilin, BalancedTensorProduct.lift_tmul, LinearMap.coe_mk,
        AddHom.coe_mk, LinearMap.id_apply]
      rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp), Finsupp.sum]
      have hbal : ∀ q : P,
          BalancedTensorProduct.tmul k A q ((s p q).unop • m) =
            (LinearMap.flip (BalancedTensorProduct.mk k A) m) (s p q • q) := fun q ↦ by
        rw [LinearMap.flip_apply, BalancedTensorProduct.mk_apply,
          ← BalancedTensorProduct.balance k A (s p q).unop q m]
        rfl
      simp_rw [hbal]
      rw [← map_sum (LinearMap.flip (BalancedTensorProduct.mk k A) m)]
      have hs_sum : ∑ q ∈ (s p).support, s p q • q = p := hs p
      rw [hs_sum, LinearMap.flip_apply, BalancedTensorProduct.mk_apply]
    | ha x y hx hy =>
      simp only [LinearMap.comp_apply, map_add, LinearMap.id_apply] at hx hy ⊢
      rw [hx, hy]
  exact Module.Projective.of_split (balancedTensorRightInc s) balancedTensorRightRet hri

omit [FiniteDimensional k B] in
private lemma projective_balancedTensorProduct_dual_right (hA : IsSymmetricAlgebra k A)
    [Module.Finite A M] [Module.Projective A M]
    {Q : Type u₂} [AddCommGroup Q] [Module k Q] [Module Bᵐᵒᵖ Q] [IsScalarTower k Bᵐᵒᵖ Q]
    [Module.Projective Bᵐᵒᵖ Q] :
    Module.Projective Aᵐᵒᵖ (BalancedTensorProduct k B Q (BimoduleDual k A B M)) := by
  have : Module.Projective Aᵐᵒᵖ (BimoduleDual k A B M) := BimoduleDual.projective_right hA
  exact projective_balancedTensorProduct_right (A := B) (B := A) (M := BimoduleDual k A B M)

/-- **Stable Bimodule Tensor–Hom Adjunction** (`[Lin18, Proposition 2.15.5]`, Equation `(3)`):
when $A$ and $B$ are finite-dimensional symmetric $k$-algebras and $M$ is a finitely generated
$(A, B)$-bimodule that is projective as a left $A$-module and as a right $B$-module,
$$\underline{\mathrm{Hom}}_A(U, V \otimes_B M^*) \simeq_k
\underline{\mathrm{Hom}}_B(U \otimes_A M, V).$$ -/
noncomputable def symmetricBimoduleStableHomEquiv
    (hA : IsSymmetricAlgebra k A) (hB : IsSymmetricAlgebra k B)
    [Module.Finite A M] [Module.Projective A M]
    [Module.Finite Bᵐᵒᵖ M] [Module.Projective Bᵐᵒᵖ M]
    (U : Type u₁) [AddCommGroup U] [Module k U] [Module Aᵐᵒᵖ U] [IsScalarTower k Aᵐᵒᵖ U]
    (V : Type u₂) [AddCommGroup V] [Module k V] [Module Bᵐᵒᵖ V] [IsScalarTower k Bᵐᵒᵖ V] :
    StableHom k Aᵐᵒᵖ U (BalancedTensorProduct k B V (BimoduleDual k A B M)) ≃ₗ[k]
      StableHom k Bᵐᵒᵖ (BalancedTensorProduct k A U M) V := by
  let E := symmetricBimoduleHomEquiv (A := A) (B := B) (M := M) hB U V
  refine Submodule.Quotient.equiv _ _ E ?_
  refine le_antisymm ?_ ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨g, rfl⟩ := hφ
    let P := BalancedTensorProduct k B V (BimoduleDual k A B M) →₀ Aᵐᵒᵖ
    let p : P →ₗ[Aᵐᵒᵖ] BalancedTensorProduct k B V (BimoduleDual k A B M) :=
      Finsupp.linearCombination Aᵐᵒᵖ id
    have hnat :=
      symmetricBimoduleHomEquiv_natural_left (A := A) (B := B) (M := M) hB (V := V) g p
    have hproj : Module.Projective Bᵐᵒᵖ (BalancedTensorProduct k A P M) :=
      projective_balancedTensorProduct_right (A := A) (B := B) (M := M)
    change E (p ∘ₗ g) ∈ projFactoringHom k Bᵐᵒᵖ (BalancedTensorProduct k A U M) V
    rw [hnat]
    exact mem_projFactoringHom_of_projective _ _
  · rintro ψ hψ
    refine ⟨E.symm ψ, ?_, E.apply_symm_apply ψ⟩
    obtain ⟨g, hg⟩ := hψ
    let Q := V →₀ Bᵐᵒᵖ
    let q : Q →ₗ[Bᵐᵒᵖ] V := Finsupp.linearCombination Bᵐᵒᵖ id
    have hnat :=
      symmetricBimoduleHomEquiv_natural_right (A := A) (B := B) (M := M) hB (U := U) q
        ((symmetricBimoduleHomEquiv (A := A) (B := B) (M := M) hB U Q).symm g)
    rw [LinearEquiv.apply_symm_apply, hg] at hnat
    have heq : E.symm ψ =
        ({ toFun := BalancedTensorProduct.map (q.restrictScalars k) LinearMap.id
            (fun b v ↦ show (q.restrictScalars k) (op b • v) = op b • (q.restrictScalars k) v from
              q.map_smul (op b) v)
            (fun _ _ ↦ rfl)
           map_add' := fun x y ↦ map_add _ x y
           map_smul' := fun a z ↦ by
             rw [RingHom.id_apply]
             induction z using BalancedTensorProduct.induction_on with
             | ht v f =>
               have h1 : a • BalancedTensorProduct.tmul k B v f =
                   BalancedTensorProduct.tmul k B v (a • f) :=
                 BalancedTensorProduct.smul_tmul_right (k := k) (A := B) Aᵐᵒᵖ a v f
               have h2 : a • BalancedTensorProduct.tmul k B (q v) f =
                   BalancedTensorProduct.tmul k B (q v) (a • f) :=
                 BalancedTensorProduct.smul_tmul_right (k := k) (A := B) Aᵐᵒᵖ a (q v) f
               rw [h1, BalancedTensorProduct.map_tmul (k := k) (A := B),
                 BalancedTensorProduct.map_tmul (k := k) (A := B)]
               exact h2.symm
             | ha x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy] } :
          BalancedTensorProduct k B Q (BimoduleDual k A B M) →ₗ[Aᵐᵒᵖ]
            BalancedTensorProduct k B V (BimoduleDual k A B M)) ∘ₗ
          ((symmetricBimoduleHomEquiv (A := A) (B := B) (M := M) hB U Q).symm g) :=
      E.injective (by rw [E.apply_symm_apply]; exact hnat.symm)
    have hproj : Module.Projective Aᵐᵒᵖ (BalancedTensorProduct k B Q (BimoduleDual k A B M)) :=
      projective_balancedTensorProduct_dual_right (M := M) hA
    rw [heq]
    exact mem_projFactoringHom_of_projective _ _

end

end StableAdjunction

end Papers.arxiv_2605_09380

end
