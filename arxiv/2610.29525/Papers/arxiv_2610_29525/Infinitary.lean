module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuolin Liu, Salvatore Tringali,
   "Kobayashi's problem for power semigroups of inverse semigroups", arXiv:2610.29525,
   https://arxiv.org/abs/2610.29525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.Localizer.Basic
public import PaperLib.GroupTheory.Semigroup.Localizer.PowerStructure
public import PaperLib.GroupTheory.Semigroup.Localizer.Witnesses
public import Papers.arxiv_2610_29525.Localizers

/-!
# Kobayashi's Problem for Power Semigroups of Inverse Semigroups: Infinitary Case

This module formalizes Section 4 of Shuolin Liu and Salvatore Tringali,
*Kobayashi's problem for power semigroups of inverse semigroups* (`arXiv:2610.29525`),
resolving Kobayashi's problem and the Tamura–Shafer global isomorphism problem in the
affirmative for the large power semigroups $\mathcal{P}(S)$ of inverse semigroups.

## Main declarations

- `Papers.arxiv_2610_29525.lem_localizers_in_power_semigroups_of_semilattices`: for every
  idempotent $e \in E(S)$ of an inverse semigroup $S$, there exists an idempotent
  $A \in E(\mathcal{P}(S))$ such that $\{e\} \in \mathrm{Loc}_{\mathcal{P}(S)}(A) \subseteq
  \{e\}\mathcal{P}(S)\{e\}$.
- `Papers.arxiv_2610_29525.example_strict_inclusion_in_localizer`: three-element semilattice
  witness showing that $\mathrm{Loc}_{\mathcal{P}(S)}(A)$ need never coincide with
  $\{e\}\mathcal{P}(S)$ or $\{e\}\mathcal{P}(S)\{e\}$.
- `Papers.arxiv_2610_29525.rem_singleton_from_sandwich_product`: if $A B A = A$ in
  $\mathcal{P}(S)$ and both $A B$ and $B A$ are singletons, then $A$ is a singleton.
- `Papers.arxiv_2610_29525.prop_singleton_idempotents_and_regularity`: a homomorphism from a
  singleton-containing subsemigroup $\mathcal{D} \le \mathcal{P}(H)$ of a regular semigroup $H$
  into $\mathcal{P}(K)$ that sends idempotent singletons to singletons restricts on singletons
  to a semigroup homomorphism $g : H \to_{\mathrm{n}*} K$ (injective whenever $\Phi$ is).
- `Papers.arxiv_2610_29525.thm_kobayashi_theorem`: every isomorphism
  $\Phi : \mathcal{P}(H) \simeq* \mathcal{P}(K)$ from the large power semigroup of an inverse
  semigroup $H$ to that of an arbitrary semigroup $K$ satisfies $\Phi(\{x\}) = \{g(x)\}$ for an
  injective homomorphism $g : H \to_{\mathrm{n}*} K$.
- `Papers.arxiv_2610_29525.cor_kobayashi_theorem` and
  `Papers.arxiv_2610_29525.cor_kobayashi_theorem_mulEquiv`: for inverse semigroups $H$ and
  $K$, every isomorphism $\Phi : \mathcal{P}(H) \simeq* \mathcal{P}(K)$ maps singletons
  bijectively onto singletons and is induced by an isomorphism $g : H \simeq* K$.
- `Papers.arxiv_2610_29525.cor_tamura_shafer_inverse_semigroups`: two inverse semigroups have
  isomorphic large power semigroups if and only if they are isomorphic.

## Source correspondence

- `sec_04.tex`:
  - :
    `lem_localizers_in_power_semigroups_of_semilattices`
  - Section 4 Example (`S = {0, e, f}`): `example_strict_inclusion_in_localizer`
  - : `rem_singleton_from_sandwich_product`
  - :
    `prop_singleton_idempotents_and_regularity`
  - : `thm_kobayashi_theorem`
  - : `cor_kobayashi_theorem`, `cor_kobayashi_theorem_mulEquiv`
  - Tamura–Shafer equivalence for inverse semigroups: `cor_tamura_shafer_inverse_semigroups`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_29525

/-- For every idempotent $e \in E(S)$ of an inverse semigroup $S$, there exists an idempotent
$A \in E(\mathcal{P}(S))$ such that
$\{e\} \in \mathrm{Loc}_{\mathcal{P}(S)}(A) \subseteq \{e\}\mathcal{P}(S)\{e\}$. -/
theorem lem_localizers_in_power_semigroups_of_semilattices
    {S : Type*} [InverseSemigroup S] {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    ∃ A : PowerSemigroup S, A * A = A ∧
      PowerSemigroup.singleton e ∈ Semigroup.Loc A (fun _ ↦ Set.univ) ∧
      Semigroup.Loc A (fun _ ↦ Set.univ) ⊆
        {Z : PowerSemigroup S | ∃ X : PowerSemigroup S,
          Z = PowerSemigroup.singleton e * X * PowerSemigroup.singleton e} := by
  obtain ⟨A, hAA, heLoc, hrange⟩ := InverseSemigroup.exists_idempotent_mem_Loc_powerSemigroup he
  refine ⟨A, hAA, heLoc, fun Z hZ ↦ ?_⟩
  obtain ⟨X, hX⟩ := hrange hZ
  rw [Set.mem_ofPred_eq]
  exact ⟨X, hX.symm⟩

private inductive ThreeSemilattice : Type
  | zero | e | f
  deriving DecidableEq

private def threeSemilatticeMul : ThreeSemilattice → ThreeSemilattice → ThreeSemilattice
  | .e, .e => .e
  | .f, .f => .f
  | _, _ => .zero

private instance : InverseSemigroup ThreeSemilattice where
  mul := threeSemilatticeMul
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  star x := x
  star_involutive _ := rfl
  star_mul a b := by cases a <;> cases b <;> rfl
  mul_star_mul_self x := by cases x <;> rfl
  comm_of_idempotent {a b} _ _ := by cases a <;> cases b <;> rfl

private lemma threeSemilattice_mul_e_eq_e_iff (x : ThreeSemilattice) :
    x * ThreeSemilattice.e = ThreeSemilattice.e ↔ x = ThreeSemilattice.e := by
  cases x <;> decide

/-- The three-element semilattice $S = \{0, e, f\}$ witnesses that for every
$A \in \mathcal{P}(S)$, $\mathrm{Loc}_{\mathcal{P}(S)}(A)$ differs from both
$\{e\}\mathcal{P}(S)$ and $\{e\}\mathcal{P}(S)\{e\}$. -/
theorem example_strict_inclusion_in_localizer :
    ∃ (S : Type) (_ : InverseSemigroup S) (e : S),
      e ∈ InverseSemigroup.idempotents S ∧
        ∀ A : PowerSemigroup S,
          Semigroup.Loc A (fun _ ↦ Set.univ) ≠
            {Z : PowerSemigroup S | ∃ X : PowerSemigroup S,
              Z = PowerSemigroup.singleton e * X} ∧
          Semigroup.Loc A (fun _ ↦ Set.univ) ≠
            {Z : PowerSemigroup S | ∃ X : PowerSemigroup S,
              Z = PowerSemigroup.singleton e * X * PowerSemigroup.singleton e} := by
  have he : ThreeSemilattice.e ∈ InverseSemigroup.idempotents ThreeSemilattice :=
    InverseSemigroup.mem_idempotents_iff.mpr rfl
  have h_idem : ∀ x : ThreeSemilattice,
      x ∈ InverseSemigroup.idempotents ThreeSemilattice := fun x ↦
    InverseSemigroup.mem_idempotents_iff.mpr (by cases x <;> rfl)
  have h_exe : ∀ x : ThreeSemilattice,
      ThreeSemilattice.e * x * ThreeSemilattice.e = ThreeSemilattice.e * x := fun x ↦ by
    rw [mul_assoc, InverseSemigroup.comm_of_idempotent (h_idem x) he,
      ← mul_assoc, InverseSemigroup.mem_idempotents_iff.mp he]
  have h_sandwich_eq : ∀ X : PowerSemigroup ThreeSemilattice,
      PowerSemigroup.singleton ThreeSemilattice.e * X *
          PowerSemigroup.singleton ThreeSemilattice.e =
        PowerSemigroup.singleton ThreeSemilattice.e * X := by
    intro X
    ext z
    simp only [PowerSemigroup.mem_mul, PowerSemigroup.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨_, rfl, x, hx, rfl⟩, _, rfl, rfl⟩
      exact ⟨ThreeSemilattice.e, rfl, x, hx, (h_exe x).symm⟩
    · rintro ⟨_, rfl, x, hx, rfl⟩
      exact ⟨ThreeSemilattice.e * x, ⟨ThreeSemilattice.e, rfl, x, hx, rfl⟩,
        ThreeSemilattice.e, rfl, h_exe x⟩
  have h_set_eq :
      {Z : PowerSemigroup ThreeSemilattice | ∃ X : PowerSemigroup ThreeSemilattice,
        Z = PowerSemigroup.singleton ThreeSemilattice.e * X} =
      {Z : PowerSemigroup ThreeSemilattice | ∃ X : PowerSemigroup ThreeSemilattice,
        Z = PowerSemigroup.singleton ThreeSemilattice.e * X *
          PowerSemigroup.singleton ThreeSemilattice.e} := by
    ext Z
    simp only [Set.mem_ofPred_eq, h_sandwich_eq]
  have h_ne : ∀ A : PowerSemigroup ThreeSemilattice,
      Semigroup.Loc A (fun _ ↦ Set.univ) ≠
        {Z : PowerSemigroup ThreeSemilattice | ∃ X : PowerSemigroup ThreeSemilattice,
          Z = PowerSemigroup.singleton ThreeSemilattice.e * X *
            PowerSemigroup.singleton ThreeSemilattice.e} := by
    intro A heq
    have h_zero_mem : PowerSemigroup.singleton ThreeSemilattice.zero ∈
        Semigroup.Loc A (fun _ ↦ Set.univ) := by
      rw [heq, Set.mem_ofPred_eq]
      exact ⟨PowerSemigroup.singleton ThreeSemilattice.zero, by
        simp only [PowerSemigroup.singleton_mul_singleton]; rfl⟩
    have h_e_mem : PowerSemigroup.singleton ThreeSemilattice.e ∈
        Semigroup.Loc A (fun _ ↦ Set.univ) := by
      rw [heq, Set.mem_ofPred_eq]
      exact ⟨PowerSemigroup.singleton ThreeSemilattice.e, by
        simp only [PowerSemigroup.singleton_mul_singleton]; rfl⟩
    have hA_eq : A = PowerSemigroup.singleton ThreeSemilattice.e := by
      have hAe := (Semigroup.mem_lLoc_univ_iff.mp h_e_mem.1).1
      refine PowerSemigroup.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hxe := PowerSemigroup.mem_singleton_iff.mp
          ((SetLike.ext_iff.mp hAe (x * ThreeSemilattice.e)).mp
            (PowerSemigroup.mem_mul.mpr ⟨x, hx, ThreeSemilattice.e, rfl, rfl⟩))
        exact PowerSemigroup.mem_singleton_iff.mpr
          ((threeSemilattice_mul_e_eq_e_iff x).mp hxe)
      · obtain ⟨a, ha, w, hw, hae⟩ := PowerSemigroup.mem_mul.mp
          ((SetLike.ext_iff.mp hAe ThreeSemilattice.e).mpr rfl)
        rw [PowerSemigroup.mem_singleton_iff] at hw
        subst hw
        rw [PowerSemigroup.mem_singleton_iff.mp hx, ← (threeSemilattice_mul_e_eq_e_iff a).mp hae]
        exact ha
    have hAf : A * PowerSemigroup.singleton ThreeSemilattice.f =
        PowerSemigroup.singleton ThreeSemilattice.zero := by
      rw [hA_eq, PowerSemigroup.singleton_mul_singleton]; rfl
    have h_uniq := (Semigroup.mem_lLoc_univ_iff.mp h_zero_mem.1).2
      (PowerSemigroup.singleton ThreeSemilattice.f) hAf
    exact absurd (PowerSemigroup.singleton_inj.mp h_uniq) (by decide)
  exact ⟨ThreeSemilattice, inferInstance, ThreeSemilattice.e, he,
    fun A ↦ ⟨h_set_eq ▸ h_ne A, h_ne A⟩⟩

/-- If $A, B \in \mathcal{P}(S)$ satisfy $A B A = A$ and both $A B$ and $B A$ are singletons,
then $A$ is itself a singleton. -/
theorem rem_singleton_from_sandwich_product {S : Type*} [Semigroup S]
    {A B : PowerSemigroup S} (hABA : A * B * A = A)
    (hAB : ∃ x : S, A * B = PowerSemigroup.singleton x)
    (hBA : ∃ y : S, B * A = PowerSemigroup.singleton y) :
    ∃ z : S, A = PowerSemigroup.singleton z :=
  PowerSemigroup.singleton_of_mul_singleton hABA hAB hBA

/-- If $H$ is a regular semigroup, $\mathcal{D}$ is a subsemigroup of $\mathcal{P}(H)$
containing every singleton, $K$ is a semigroup, and $\Phi : \mathcal{D} \to_{\mathrm{n}*}
\mathcal{P}(K)$ sends every idempotent singleton to a singleton, then there exists a semigroup
homomorphism $g : H \to_{\mathrm{n}*} K$ such that $\Phi(\{x\}) = \{g(x)\}$ for all $x \in H$,
and $g$ is injective whenever $\Phi$ is injective. -/
theorem prop_singleton_idempotents_and_regularity
    {H K : Type*} [Semigroup H] [Semigroup K] (hH : Semigroup.IsRegular H)
    {D : Subsemigroup (PowerSemigroup H)}
    (hsingle : ∀ x : H, PowerSemigroup.singleton x ∈ D)
    (Φ : D →ₙ* PowerSemigroup K)
    (hidem : ∀ e ∈ InverseSemigroup.idempotents H,
      ∃ k : K, Φ ⟨PowerSemigroup.singleton e, hsingle e⟩ = PowerSemigroup.singleton k) :
    ∃ g : H →ₙ* K,
      (∀ x : H,
        Φ ⟨PowerSemigroup.singleton x, hsingle x⟩ = PowerSemigroup.singleton (g x)) ∧
      (Function.Injective Φ → Function.Injective g) :=
  Semigroup.exists_hom_singleton_of_isRegular hH hsingle Φ hidem

private lemma mem_Loc_top_univ_iff {S : Type*} [Semigroup S]
    {A E : (⊤ : Subsemigroup (PowerSemigroup S))} :
    E ∈ Semigroup.Loc A (fun _ ↦ Set.univ) ↔
      (E : PowerSemigroup S) ∈ Semigroup.Loc (A : PowerSemigroup S) (fun _ ↦ Set.univ) := by
  simp only [Semigroup.mem_Loc_univ_iff, Semigroup.mem_lLoc_univ_iff,
    Semigroup.mem_rLoc_univ_iff, Subtype.ext_iff, MulMemClass.coe_mul]
  exact ⟨fun ⟨⟨hAE, hL⟩, ⟨hEA, hR⟩⟩ ↦
      ⟨⟨hAE, fun Z hAZ ↦ hL ⟨Z, trivial⟩ hAZ⟩, ⟨hEA, fun Z hZA ↦ hR ⟨Z, trivial⟩ hZA⟩⟩,
    fun ⟨⟨hAE, hL⟩, ⟨hEA, hR⟩⟩ ↦
      ⟨⟨hAE, fun Z hAZ ↦ hL Z.1 hAZ⟩, ⟨hEA, fun Z hZA ↦ hR Z.1 hZA⟩⟩⟩

/-- Every multiplicative isomorphism $\Phi : \mathcal{P}(H) \simeq* \mathcal{P}(K)$ from the
large power semigroup of an inverse semigroup $H$ to the large power semigroup of a semigroup
$K$ satisfies $\Phi(\{x\}) = \{g(x)\}$ for all $x \in H$ for some injective semigroup
homomorphism $g : H \to_{\mathrm{n}*} K$. -/
theorem thm_kobayashi_theorem
    {H K : Type*} [InverseSemigroup H] [Semigroup K]
    (Φ : PowerSemigroup H ≃* PowerSemigroup K) :
    ∃ g : H →ₙ* K, Function.Injective g ∧
      ∀ x : H, Φ (PowerSemigroup.singleton x) = PowerSemigroup.singleton (g x) := by
  let D : Subsemigroup (PowerSemigroup H) := ⊤
  have hsingle : ∀ x : H, PowerSemigroup.singleton x ∈ D := fun _ ↦ trivial
  let Φ' : D →ₙ* PowerSemigroup K :=
    { toFun := fun X ↦ Φ X.1
      map_mul' := fun X Y ↦ map_mul Φ X.1 Y.1 }
  have hidem : ∀ e ∈ InverseSemigroup.idempotents H,
      ∃ k : K, Φ' ⟨PowerSemigroup.singleton e, hsingle e⟩ = PowerSemigroup.singleton k := by
    intro e he
    obtain ⟨A, hAA, heLoc, hrange⟩ := InverseSemigroup.exists_idempotent_mem_Loc_powerSemigroup he
    let E : PowerSemigroup K := Φ (PowerSemigroup.singleton e)
    let B : PowerSemigroup K := Φ A
    have hee : PowerSemigroup.singleton e * PowerSemigroup.singleton e =
        PowerSemigroup.singleton e := by
      rw [PowerSemigroup.singleton_mul_singleton, InverseSemigroup.mem_idempotents_iff.mp he]
    have hEE : E * E ≤ E := le_of_eq (by rw [← map_mul, hee])
    have hBB : B * B = B := by rw [← map_mul, hAA]
    have hELoc : E ∈ Semigroup.Loc B (fun _ ↦ Set.univ) :=
      (MulEquiv.image_Loc_univ Φ A) ▸ Set.mem_image_of_mem Φ heLoc
    have hrangeK : Semigroup.Loc B (fun _ ↦ Set.univ) ⊆
        Set.range fun Y : PowerSemigroup K ↦ E * Y * E := by
      intro Z hZ
      rw [← MulEquiv.image_Loc_univ Φ A] at hZ
      obtain ⟨W, hW, rfl⟩ := hZ
      obtain ⟨X, hX⟩ := hrange hW
      exact ⟨Φ X, by dsimp only; rw [← map_mul, ← map_mul]; exact congrArg Φ hX⟩
    let D_K : Subsemigroup (PowerSemigroup K) := ⊤
    let B_top : D_K := ⟨B, trivial⟩
    let E_top : D_K := ⟨E, trivial⟩
    have hher : PowerSemigroup.IsHereditary (D_K : Set (PowerSemigroup K)) :=
      PowerSemigroup.isHereditary_univ
    have hunion : PowerSemigroup.IsUnionClosed (D_K : Set (PowerSemigroup K)) :=
      PowerSemigroup.isUnionClosed_univ
    obtain ⟨k, _, hk⟩ := PowerSemigroup.exists_idempotent_singleton_of_mem_Loc_univ
      (A := B_top) (E := E_top) hher hunion (Subtype.ext hBB) hEE
      (mem_Loc_top_univ_iff.mpr hELoc) (fun Z hZ ↦ by
        obtain ⟨Y, hY⟩ := hrangeK (mem_Loc_top_univ_iff.mp hZ)
        exact ⟨⟨Y, trivial⟩, Subtype.ext hY⟩)
    exact ⟨k, hk⟩
  obtain ⟨g, hg, hinj⟩ := Semigroup.exists_hom_singleton_of_isRegular
    (InverseSemigroup.isRegular H) hsingle Φ' hidem
  exact ⟨g, hinj (Φ.injective.comp Subtype.coe_injective), hg⟩

private lemma exists_mulEquiv_singleton_of_powerMulEquiv
    {H K : Type*} [InverseSemigroup H] [InverseSemigroup K]
    (Φ : PowerSemigroup H ≃* PowerSemigroup K) :
    ∃ g : H ≃* K, ∀ x : H, Φ (PowerSemigroup.singleton x) = PowerSemigroup.singleton (g x) := by
  obtain ⟨g, hg_inj, hg⟩ := thm_kobayashi_theorem Φ
  obtain ⟨f, _, hf⟩ := thm_kobayashi_theorem Φ.symm
  have hgf : ∀ y : K, g (f y) = y := fun y ↦ PowerSemigroup.singleton_inj.mp <| by
    rw [← hg (f y), ← hf y, Φ.apply_symm_apply]
  exact ⟨{ toFun := g
           invFun := f
           left_inv := fun x ↦ hg_inj (hgf (g x))
           right_inv := hgf
           map_mul' := map_mul g }, hg⟩

/-- For inverse semigroups $H$ and $K$, every multiplicative isomorphism
$\Phi : \mathcal{P}(H) \simeq* \mathcal{P}(K)$ maps the singletons of $H$ bijectively onto
the singletons of $K$. -/
theorem cor_kobayashi_theorem
    {H K : Type*} [InverseSemigroup H] [InverseSemigroup K]
    (Φ : PowerSemigroup H ≃* PowerSemigroup K) :
    Set.BijOn Φ (Set.range PowerSemigroup.singleton) (Set.range PowerSemigroup.singleton) := by
  obtain ⟨g, hg⟩ := exists_mulEquiv_singleton_of_powerMulEquiv Φ
  refine ⟨?_, Φ.injective.injOn, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨g x, (hg x).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨PowerSemigroup.singleton (g.symm y), ⟨g.symm y, rfl⟩,
      by rw [hg, g.apply_symm_apply]⟩

/-- For inverse semigroups $H$ and $K$, every multiplicative isomorphism
$\Phi : \mathcal{P}(H) \simeq* \mathcal{P}(K)$ is induced on singletons by a multiplicative
isomorphism $g : H \simeq* K$. -/
theorem cor_kobayashi_theorem_mulEquiv
    {H K : Type*} [InverseSemigroup H] [InverseSemigroup K]
    (Φ : PowerSemigroup H ≃* PowerSemigroup K) :
    ∃ g : H ≃* K, ∀ x : H, Φ (PowerSemigroup.singleton x) = PowerSemigroup.singleton (g x) :=
  exists_mulEquiv_singleton_of_powerMulEquiv Φ

/-- Two inverse semigroups have isomorphic large power semigroups if and only if they are
isomorphic. -/
theorem cor_tamura_shafer_inverse_semigroups
    {H K : Type*} [InverseSemigroup H] [InverseSemigroup K] :
    Nonempty (PowerSemigroup H ≃* PowerSemigroup K) ↔ Nonempty (H ≃* K) := by
  constructor
  · rintro ⟨Φ⟩
    obtain ⟨g, _⟩ := cor_kobayashi_theorem_mulEquiv Φ
    exact ⟨g⟩
  · rintro ⟨g⟩
    exact ⟨augmentation g⟩

end Papers.arxiv_2610_29525
