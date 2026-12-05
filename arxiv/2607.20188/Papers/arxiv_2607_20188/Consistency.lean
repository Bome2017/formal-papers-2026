module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Urciuoli, "A Machine-checked
   Proof of Consistency for Impredicative Pure Type Systems", arXiv:2607.20188,
   https://arxiv.org/abs/2607.20188v1, DOI: https://doi.org/10.4204/EPTCS.449.15 (EPTCS 449,
   2026, pp. 239-257). Original paper copyright (c) 2026 Sebastián Urciuoli (© S. Urciuoli),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_20188.SubjectReduction
public import Papers.arxiv_2607_20188.NormalForms

/-!
# Logical Consistency and Validity of Falsehood for Impredicative Pure Type Systems

This module formalizes under standard Lean axioms the logical consistency metatheory of weakly
normalizing Pure Type Systems (PTS) presented with Stoughton's simultaneous capture-avoiding
substitutions, the exact axiom-and-rule characterization of valid impredicative falsehood types
$\Pi[x : s] x$, the contrast between predicative and impredicative systems in Barendregt's
$\lambda$-cube, and an unconditional normalization, consistency, and joint non-vacuity witness on
the minimal impredicative system `impredicativeCorePTS`.

Combining Church–Rosser confluence up to $\alpha$-conversion, product injectivity, Subject
Reduction, and soundness and completeness of inductive normal and neutral forms (`Nf` and `Ne`), we
first establish that no normal-form term inhabits a variable type $z$ in a singleton sort context
$z : s$, nor does any normal-form term inhabit $\Pi[x : s] x$ in the empty context. For any weakly
normalizing PTS, many-step Subject Reduction and normal-form completeness immediately rule out
arbitrary closed inhabitants of $\Pi[x : s] x$. We then prove that $\Pi[x : s] x$ has sort $t$ in
the empty context if and only if the PTS admits a sort $u$ with $(s, u) \in \mathcal{A}$ and
$(u, s, t) \in \mathcal{R}$, separating impredicative $\lambda$-cube calculi ($\lambda 2$,
$\lambda\text{P}2$, $\lambda\omega$, $\lambda\text{C}$, and `impredicativeCorePTS`) from
predicative $\lambda\text{P}$. Finally, we prove unconditionally under standard Lean axioms that
`impredicativeCorePTS` is weakly normalizing, logically consistent, and simultaneously inhabited by
nontrivial polymorphic types and $\beta$-redexes.

## Main declarations

* `Papers.arxiv_2607_20188.exists_mem_ctx_pi_of_ne_hasType_app`,
  `Papers.arxiv_2607_20188.exists_mem_ctx_of_ne_hasType`: Context-lookup and product-type
  characterization of head variables of well-typed neutral applications and neutral terms.
* `Papers.arxiv_2607_20188.eq_const_of_isNormal_of_betaConv`,
  `Papers.arxiv_2607_20188.eq_const_of_nf_of_betaConv`,
  `Papers.arxiv_2607_20188.eq_var_of_isNormal_of_betaConv`: Syntactic collapse of
  $\beta$-conversion to equality when an operational or inductive normal form converts to a sort or
  variable.
* `Papers.arxiv_2607_20188.not_hasType_singleton_var_of_nf`,
  `Papers.arxiv_2607_20188.not_hasType_singleton_var_of_isNormal`: Primitive normal-form
  consistency in a singleton sort context $z : \mathsf{c}\ s$.
* `Papers.arxiv_2607_20188.not_hasType_nil_of_ne`,
  `Papers.arxiv_2607_20188.not_hasType_nil_of_isNeutral`,
  `Papers.arxiv_2607_20188.not_hasType_nil_falsehood_of_nf`,
  `Papers.arxiv_2607_20188.not_hasType_nil_falsehood_of_isNormal`: Uninhabitability of arbitrary
  types by neutral terms and of $\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ by normal forms in the
  empty context.
* `Papers.arxiv_2607_20188.consistency_of_normalizing`,
  `Papers.arxiv_2607_20188.not_hasType_singleton_var_of_normalizing`: Logical consistency of any
  weakly normalizing Pure Type System.
* `Papers.arxiv_2607_20188.hasType_nil_falsehood_iff`,
  `Papers.arxiv_2607_20188.exists_hasType_nil_falsehood_iff`,
  `Papers.arxiv_2607_20188.not_hasType_lambdaPPTS_falsehood`,
  `Papers.arxiv_2607_20188.not_exists_hasType_lambdaPPTS_falsehood`,
  `Papers.arxiv_2607_20188.impredicative_cube_falsehood_validity`: Exact characterization of
  well-sortedness of $\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ and the $\lambda$-cube separation
  between predicative $\lambda\text{P}$ and impredicative calculi.
* `Papers.arxiv_2607_20188.normalizing_impredicativeCorePTS`,
  `Papers.arxiv_2607_20188.consistency_impredicativeCorePTS`,
  `Papers.arxiv_2607_20188.impredicativeCorePTS_joint_witness_nat`: Unconditional normalization,
  logical consistency, and joint non-vacuity witness for `impredicativeCorePTS`.

## Source correspondence

* `main.tex`, `\label{lemma:headNeutralFun}` (Section 5.3):
  `exists_mem_ctx_pi_of_ne_hasType_app`.
* `\label{lemma:normalTermConvertsToSort}` (Section 5.3): `eq_const_of_isNormal_of_betaConv`,
  `eq_const_of_nf_of_betaConv`.
* `\label{lemma:primitiveConsistency}` (Section 5.3): `not_hasType_singleton_var_of_nf`.
* `\label{lemma:consistency}` item (i) (Section 5.3): `not_hasType_nil_of_ne`.
* `\label{lemma:consistency}`, `\label{lemma:consistencyNf}` item (ii) (Section 5.3):
  `not_hasType_nil_falsehood_of_nf`.
* `\label{theo:consistency}` (Section 5.3, Theorem 3): `consistency_of_normalizing`.
* Section 5.4 (`Section5/ValidityFalsehood.html`, lines 1421–1448): `hasType_nil_falsehood_iff`,
  `exists_hasType_nil_falsehood_iff`, `not_hasType_lambdaPPTS_falsehood`,
  `impredicative_cube_falsehood_validity`, `normalizing_impredicativeCorePTS`,
  `consistency_impredicativeCorePTS`, `impredicativeCorePTS_joint_witness_nat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20188

/-! ### Head Variables of Well-Typed Neutral Forms and Normal-Form Sort Conversion -/

/-- For any well-typed application $M \cdot N$ whose function subterm `M` is an inductive neutral
form with head variable `x`, the context `Γ` binds `x` to a type $\beta$-convertible to a dependent
product $\Pi[y : C] D$. -/
theorem exists_mem_ctx_pi_of_ne_hasType_app {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {M N A : Term 𝒮 𝒱}
    (hNe : Ne x M) (hT : HasType P Γ (.app M N) A) :
    ∃ y B C D, (x, B) ∈ Γ ∧ BetaConv B (.pi y C D) := by
  induction M generalizing N A with
  | const _ => nomatch hNe
  | lam _ _ _ _ _ => nomatch hNe
  | pi _ _ _ _ _ => nomatch hNe
  | var z =>
    obtain rfl := ne_var_iff.mp hNe
    obtain ⟨y, C, D, hVar, _, _⟩ := hasType_app_inversion hT
    obtain ⟨B, _, hmem, hconv⟩ := hasType_var_inversion hVar
    exact ⟨y, B, C, D, hmem, hconv.symm⟩
  | app M₁ M₂ ih₁ _ =>
    obtain ⟨hNe₁, _⟩ := ne_app_iff.mp hNe
    obtain ⟨_, _, _, hApp₁, _, _⟩ := hasType_app_inversion hT
    exact ih₁ hNe₁ hApp₁

/-- For any well-typed inductive neutral term `M` with head variable `x` in context `Γ`, the head
variable `x` is declared in `Γ`. -/
theorem exists_mem_ctx_of_ne_hasType {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {Γ : Ctx 𝒮 𝒱} {x : 𝒱} {M A : Term 𝒮 𝒱}
    (hNe : Ne x M) (hT : HasType P Γ M A) :
    ∃ B, (x, B) ∈ Γ := by
  induction M generalizing A with
  | const _ => nomatch hNe
  | lam _ _ _ _ _ => nomatch hNe
  | pi _ _ _ _ _ => nomatch hNe
  | var z =>
    obtain rfl := ne_var_iff.mp hNe
    obtain ⟨B, _, hmem, _⟩ := hasType_var_inversion hT
    exact ⟨B, hmem⟩
  | app M₁ _ ih₁ _ =>
    obtain ⟨hNe₁, _⟩ := ne_app_iff.mp hNe
    obtain ⟨_, _, _, hM₁, _, _⟩ := hasType_app_inversion hT
    exact ih₁ hNe₁ hM₁

/-- Any operational normal form `A` that is $\beta$-convertible to a sort constant $\mathsf{c}\ s$
is syntactically equal to $\mathsf{c}\ s$. -/
theorem eq_const_of_isNormal_of_betaConv {𝒞 𝒱 : Type*} [Denumerable 𝒱]
    {A : Term 𝒞 𝒱} {s : 𝒞} (hnf : IsNormal A) (hconv : BetaConv A (.const s)) :
    A = .const s := by
  obtain ⟨B, C, hAB, hsC, hα⟩ := church_rosser_conv hconv
  obtain rfl := manyStepBeta_const_iff.mp hsC
  obtain rfl := eq_of_isNormal_of_manyStepBeta hnf hAB
  exact alphaConv_const_iff.mp hα.symm

/-- Any inductive normal form `A` that is $\beta$-convertible to a sort constant $\mathsf{c}\ s$ is
syntactically equal to $\mathsf{c}\ s$. -/
theorem eq_const_of_nf_of_betaConv {𝒞 𝒱 : Type*} [Denumerable 𝒱]
    {A : Term 𝒞 𝒱} {s : 𝒞} (hNf : Nf A) (hconv : BetaConv A (.const s)) :
    A = .const s :=
  eq_const_of_isNormal_of_betaConv (isNormal_of_nf hNf) hconv

/-- Any operational normal form `A` that is $\beta$-convertible to a variable $\mathsf{v}\ x$ is
syntactically equal to $\mathsf{v}\ x$. -/
theorem eq_var_of_isNormal_of_betaConv {𝒞 𝒱 : Type*} [Denumerable 𝒱]
    {A : Term 𝒞 𝒱} {x : 𝒱} (hnf : IsNormal A) (hconv : BetaConv A (.var x)) :
    A = .var x := by
  obtain ⟨B, C, hAB, hxC, hα⟩ := church_rosser_conv hconv
  obtain rfl := manyStepBeta_var_iff.mp hxC
  obtain rfl := eq_of_isNormal_of_manyStepBeta hnf hAB
  exact alphaConv_var_iff.mp hα.symm

/-! ### Primitive Normal-Form Consistency and Empty-Context Uninhabitability -/

/-- Primitive normal-form consistency: no inductive normal form `M` can be assigned the variable
type $\mathsf{v}\ z$ in a singleton sort context $[(z, \mathsf{c}\ s)]$. -/
theorem not_hasType_singleton_var_of_nf {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {z : 𝒱} {s : 𝒮} {M : Term 𝒮 𝒱} (hNf : Nf M) :
    ¬ HasType P [(z, .const s)] M (.var z) := by
  intro hT
  cases hNf with
  | sort _ =>
    obtain ⟨_, _, _, hconv⟩ := hasType_const_inversion hT
    exact not_betaConv_var_const hconv
  | lam _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hconv⟩ := hasType_lam_inversion hT
    exact not_betaConv_var_pi hconv
  | pi _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hconv⟩ := hasType_pi_inversion hT
    exact not_betaConv_var_const hconv
  | neu hNe =>
    cases hNe with
    | var x =>
      obtain ⟨B, _, hmem, hconv⟩ := hasType_var_inversion hT
      have hEq := List.mem_singleton.mp hmem
      injection hEq with _ hB
      subst hB
      exact not_betaConv_var_const hconv
    | app hNe₁ _ =>
      obtain ⟨_, B, _, _, hmem, hconv⟩ := exists_mem_ctx_pi_of_ne_hasType_app hNe₁ hT
      have hEq := List.mem_singleton.mp hmem
      injection hEq with _ hB
      subst hB
      exact not_betaConv_pi_const hconv.symm

/-- Operational normal-form primitive consistency: no operational normal form `M` can be assigned
the variable type $\mathsf{v}\ z$ in a singleton sort context $[(z, \mathsf{c}\ s)]$. -/
theorem not_hasType_singleton_var_of_isNormal {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {z : 𝒱} {s : 𝒮} {M : Term 𝒮 𝒱} (hnf : IsNormal M) :
    ¬ HasType P [(z, .const s)] M (.var z) :=
  fun hT ↦ not_hasType_singleton_var_of_nf (nf_of_hasType_of_isNormal hT hnf) hT

/-- Empty-context uninhabitability for inductive neutral forms: no inductive neutral term `M` is
typeable in the empty context. -/
theorem not_hasType_nil_of_ne {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {M : Term 𝒮 𝒱} {y : 𝒱} {A : Term 𝒮 𝒱} (hNe : Ne y M) :
    ¬ HasType P [] M A := by
  intro hT
  obtain ⟨_, hmem⟩ := exists_mem_ctx_of_ne_hasType hNe hT
  nomatch hmem

/-- Empty-context uninhabitability for operational neutral forms: no operational neutral term `M`
is typeable in the empty context. -/
theorem not_hasType_nil_of_isNeutral {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {M A : Term 𝒮 𝒱} (hne : IsNeutral M) :
    ¬ HasType P [] M A := by
  intro hT
  obtain ⟨y, hNe⟩ := exists_ne_of_hasType_of_isNeutral hT hne
  exact not_hasType_nil_of_ne hNe hT

/-- Normal-form consistency: no inductive normal form `M` inhabits the impredicative falsehood type
$\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ in the empty context of any Pure Type System. -/
theorem not_hasType_nil_falsehood_of_nf {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {M : Term 𝒮 𝒱} {x : 𝒱} {s : 𝒮} (hNf : Nf M) :
    ¬ HasType P [] M (.pi x (.const s) (.var x)) := by
  intro hT
  cases hNf with
  | sort _ =>
    obtain ⟨_, _, _, hconv⟩ := hasType_const_inversion hT
    exact not_betaConv_pi_const hconv
  | pi _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hconv⟩ := hasType_pi_inversion hT
    exact not_betaConv_pi_const hconv
  | neu hNe =>
    exact not_hasType_nil_of_ne hNe hT
  | @lam y A N hNfA hNfN =>
    obtain ⟨_, y', z, B, _, _, hN_open, _, hconv_pi⟩ := hasType_lam_inversion hT
    obtain ⟨hconv_dom, hconv_cod⟩ := product_injectivity hconv_pi
    have hA_eq : A = .const s :=
      eq_const_of_isNormal_of_betaConv (isNormal_of_nf hNfA) hconv_dom.symm
    subst hA_eq
    have hconv_z : BetaConv (.var z) (unarySub B y' (.var z)) := by
      simpa using hconv_cod z
    have hctx : ValidCtx P [(z, .const s)] := validCtx_of_hasType hN_open
    have hz_sort : HasType P [(z, .const s)] (.var z) (.const s) :=
      .var hctx List.mem_cons_self
    have hN_z : HasType P [(z, .const s)] (unarySub N y (.var z)) (.var z) :=
      .conv hN_open hz_sort hconv_z.symm
    have hNf_open : Nf (unarySub N y (.var z)) := by
      rw [unarySub_def]
      exact nf_sub_of_isRenaming isRenaming_updateSub_idSub hNfN
    exact not_hasType_singleton_var_of_nf hNf_open hN_z

/-- Operational normal-form consistency: no operational normal form `M` inhabits
$\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ in the empty context of any Pure Type System. -/
theorem not_hasType_nil_falsehood_of_isNormal {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {M : Term 𝒮 𝒱} {x : 𝒱} {s : 𝒮} (hnf : IsNormal M) :
    ¬ HasType P [] M (.pi x (.const s) (.var x)) :=
  fun hT ↦ not_hasType_nil_falsehood_of_nf (nf_of_hasType_of_isNormal hT hnf) hT

/-! ### Logical Consistency of Weakly Normalizing Pure Type Systems -/

/-- Logical Consistency of Weakly Normalizing Pure Type Systems: if `P` is weakly normalizing, then
no $\lambda$-term `M` inhabits $\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ in the empty context for
any variable `x` and sort `s`. -/
theorem consistency_of_normalizing {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    (hNorm : Normalizing (𝒱 := 𝒱) P) {x : 𝒱} {s : 𝒮} :
    ¬ ∃ M, HasType P [] M (.pi x (.const s) (.var x)) := by
  rintro ⟨M, hT⟩
  obtain ⟨N, hnfN, hred⟩ := weaklyNormalizing_iff.mp (normalizing_iff.mp hNorm hT).1
  have hTN : HasType P [] N (.pi x (.const s) (.var x)) :=
    subject_reduction_manyStep hT hred
  have hNfN : Nf N := nf_of_hasType_of_isNormal hTN hnfN
  exact not_hasType_nil_falsehood_of_nf hNfN hTN

/-- In any weakly normalizing Pure Type System `P`, no $\lambda$-term `M` inhabits the variable type
$\mathsf{v}\ z$ in a singleton sort context $[(z, \mathsf{c}\ s)]$. -/
theorem not_hasType_singleton_var_of_normalizing {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    (hNorm : Normalizing (𝒱 := 𝒱) P) {z : 𝒱} {s : 𝒮} :
    ¬ ∃ M, HasType P [(z, .const s)] M (.var z) := by
  rintro ⟨M, hT⟩
  obtain ⟨N, hnfN, hred⟩ := weaklyNormalizing_iff.mp (normalizing_iff.mp hNorm hT).1
  have hTN : HasType P [(z, .const s)] N (.var z) :=
    subject_reduction_manyStep hT hred
  exact not_hasType_singleton_var_of_isNormal hnfN hTN

/-! ### Validity of the Uninhabited Type and Impredicativity in the $\lambda$-Cube -/

/-- Exact characterization of validity of the uninhabited falsehood type:
$\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ has sort $\mathsf{c}\ t$ in the empty context of `P` if
and only if there exists a sort `u` with `P.ax s u` and `P.rule u s t`. -/
theorem hasType_nil_falsehood_iff {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {x : 𝒱} {s t : 𝒮} :
    HasType P ([] : Ctx 𝒮 𝒱) (.pi x (.const s) (.var x)) (.const t) ↔
      ∃ u, P.ax s u ∧ P.rule u s t := by
  refine ⟨fun h ↦ ?_, fun ⟨_, hax, hrule⟩ ↦ hasType_falsehood_of_ax_rule hax hrule⟩
  obtain ⟨s₁, s₂, s₃, y, hrule, hs, _, hy, hconv_t⟩ := hasType_pi_inversion h
  have ht_eq : (.const t : Term 𝒮 𝒱) = .const s₃ :=
    eq_const_of_isNormal_of_betaConv (isNormal_const t) hconv_t
  injection ht_eq with ht
  subst ht
  obtain ⟨u, _, hax_su, hconv_s₁⟩ := hasType_const_inversion hs
  have hs₁_eq : (.const s₁ : Term 𝒮 𝒱) = .const u :=
    eq_const_of_isNormal_of_betaConv (isNormal_const s₁) hconv_s₁
  injection hs₁_eq with hs₁
  subst hs₁
  rw [unarySub_var_self] at hy
  obtain ⟨B, _, hmem, hconv_s₂⟩ := hasType_var_inversion hy
  have hmem_eq := List.mem_singleton.mp hmem
  injection hmem_eq with _ hB
  subst hB
  have hs₂_eq : (.const s₂ : Term 𝒮 𝒱) = .const s :=
    eq_const_of_isNormal_of_betaConv (isNormal_const s₂) hconv_s₂
  injection hs₂_eq with hs₂
  subst hs₂
  exact ⟨_, hax_su, hrule⟩

/-- The uninhabited falsehood type $\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ is typeable at some
type `A` in the empty context of `P` if and only if there exist sorts `u` and `t` with `P.ax s u`
and `P.rule u s t`. -/
theorem exists_hasType_nil_falsehood_iff {𝒮 𝒱 : Type*} [Denumerable 𝒱] {P : PTS 𝒮}
    {x : 𝒱} {s : 𝒮} :
    (∃ A, HasType P ([] : Ctx 𝒮 𝒱) (.pi x (.const s) (.var x)) A) ↔
      ∃ u t, P.ax s u ∧ P.rule u s t := by
  refine ⟨fun ⟨A, hA⟩ ↦ ?_, fun ⟨_, t, hax, hrule⟩ ↦ ⟨.const t,
    hasType_falsehood_of_ax_rule hax hrule⟩⟩
  obtain ⟨_, _, t, y, hrule, hs, hy_fresh, hy, _⟩ := hasType_pi_inversion hA
  obtain ⟨u, hax, hrule'⟩ := hasType_nil_falsehood_iff.mp (.prod hs hy hrule hy_fresh)
  exact ⟨u, t, hax, hrule'⟩

/-- Negative $\lambda$-cube contrast: in the predicative dependent type system $\lambda\text{P}$
(`lambdaPPTS`, Edinburgh LF), $\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ cannot be assigned any sort
$\mathsf{c}\ t$ in the empty context. -/
theorem not_hasType_lambdaPPTS_falsehood {𝒱 : Type*} [Denumerable 𝒱]
    (x : 𝒱) (s t : CubeSort) :
    ¬ HasType lambdaPPTS ([] : Ctx CubeSort 𝒱) (.pi x (.const s) (.var x)) (.const t) := by
  rw [hasType_nil_falsehood_iff]
  rintro ⟨_, hax, hrule⟩
  rcases lambdaPPTS_ax.mp hax with ⟨rfl, rfl⟩
  rcases lambdaPPTS_rule.mp hrule with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> cases h

/-- Stronger negative $\lambda$-cube contrast: in predicative $\lambda\text{P}$ (`lambdaPPTS`),
$\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ is completely untypeable in the empty context at every
candidate type `A`. -/
theorem not_exists_hasType_lambdaPPTS_falsehood {𝒱 : Type*} [Denumerable 𝒱]
    (x : 𝒱) (s : CubeSort) :
    ¬ ∃ A, HasType lambdaPPTS ([] : Ctx CubeSort 𝒱) (.pi x (.const s) (.var x)) A := by
  rw [exists_hasType_nil_falsehood_iff]
  rintro ⟨u, t, hax, hrule⟩
  exact not_hasType_lambdaPPTS_falsehood (𝒱 := 𝒱) x s t
    (hasType_nil_falsehood_iff.mpr ⟨u, hax, hrule⟩)

/-- Summary of impredicative falsehood formation across Barendregt's $\lambda$-cube:
`impredicativeCorePTS`, System $F$ (`systemFPTS`), $\lambda\text{P}2$ (`lambdaP2PTS`),
$\lambda\omega$ (`lambdaOmegaPTS`), and the Calculus of Constructions (`calculusOfConstructionsPTS`)
all type $\Pi[x : *] x : *$ in the empty context via `hasType_nil_falsehood_iff`, whereas
predicative $\lambda\text{P}$ (`lambdaPPTS`) rejects $\Pi[x : s] x : t$ for all sorts
$s, t \in \{*, \square\}$. -/
theorem impredicative_cube_falsehood_validity {𝒱 : Type*} [Denumerable 𝒱] (x : 𝒱) :
    HasType impredicativeCorePTS ([] : Ctx CubeSort 𝒱) (.pi x (.const .star) (.var x))
      (.const .star) ∧
    HasType systemFPTS ([] : Ctx CubeSort 𝒱) (.pi x (.const .star) (.var x)) (.const .star) ∧
    HasType lambdaP2PTS ([] : Ctx CubeSort 𝒱) (.pi x (.const .star) (.var x)) (.const .star) ∧
    HasType lambdaOmegaPTS ([] : Ctx CubeSort 𝒱) (.pi x (.const .star) (.var x)) (.const .star) ∧
    HasType calculusOfConstructionsPTS ([] : Ctx CubeSort 𝒱) (.pi x (.const .star) (.var x))
      (.const .star) ∧
    ∀ s t : CubeSort,
      ¬ HasType lambdaPPTS ([] : Ctx CubeSort 𝒱) (.pi x (.const s) (.var x)) (.const t) :=
  ⟨hasType_impredicativeCorePTS_falsehood x,
   hasType_systemFPTS_falsehood x,
   hasType_lambdaP2PTS_falsehood x,
   hasType_lambdaOmegaPTS_falsehood x,
   hasType_calculusOfConstructionsPTS_falsehood x,
   not_hasType_lambdaPPTS_falsehood x⟩

/-! ### Unconditional Normalization, Consistency, and Joint Non-Vacuity of `impredicativeCorePTS` -/

section ImpredicativeCoreWitness

/-- Total number of application nodes in an untyped $\lambda$-term. -/
private def appCount {𝒞 𝒱 : Type*} : Term 𝒞 𝒱 → ℕ
  | .const _ => 0
  | .var _ => 0
  | .lam _ A B => appCount A + appCount B
  | .pi _ A B => appCount A + appCount B
  | .app M N => 1 + appCount M + appCount N

private lemma appCount_sub_of_zero {𝒞 𝒱 : Type*} [Denumerable 𝒱] (M : Term 𝒞 𝒱) {σ : Sub 𝒞 𝒱}
    (hσ : ∀ u, appCount (σ u) = 0) : appCount (sub M σ) = appCount M := by
  have upd : ∀ {τ : Sub 𝒞 𝒱}, (∀ u, appCount (τ u) = 0) →
      ∀ (x w u : 𝒱), appCount (updateSub τ x (.var w) u) = 0 := fun hτ x w u ↦ by
    by_cases h : u = x <;> simp [h, appCount, hτ u]
  induction M generalizing σ with
  | const _ => rfl
  | var x => exact hσ x
  | app _ _ ih₁ ih₂ => simp only [sub_app, appCount, ih₁ hσ, ih₂ hσ]
  | lam x _ _ ihA ihD => rw [sub_lam]; dsimp only [appCount]; rw [ihA hσ, ihD (upd hσ x _)]
  | pi x _ _ ihA ihB => rw [sub_pi]; dsimp only [appCount]; rw [ihA hσ, ihB (upd hσ x _)]

/-- Syntactic class of $\lambda$-free, application-free expressions built solely from constants,
variables, and $\Pi$-types. -/
private def NoLamNoApp {𝒞 𝒱 : Type*} : Term 𝒞 𝒱 → Prop
  | .const _ => True
  | .var _ => True
  | .pi _ A B => NoLamNoApp A ∧ NoLamNoApp B
  | .lam _ _ _ => False
  | .app _ _ => False

private lemma appCount_eq_zero_of_noLamNoApp {𝒞 𝒱 : Type*} {T : Term 𝒞 𝒱}
    (h : NoLamNoApp T) : appCount T = 0 := by
  induction T with
  | const _ | var _ => rfl
  | lam _ _ _ _ _ | app _ _ _ _ => nomatch h
  | pi _ _ _ ihA ihB => simp only [appCount, ihA h.1, ihB h.2]

private lemma isNormal_of_noLamNoApp {𝒞 𝒱 : Type*} [Denumerable 𝒱] {T : Term 𝒞 𝒱}
    (h : NoLamNoApp T) : IsNormal T := by
  induction T with
  | const s => exact isNormal_const s
  | var x => exact isNormal_var x
  | lam _ _ _ _ _ | app _ _ _ _ => nomatch h
  | pi _ _ _ ihA ihB => exact isNormal_pi_iff.mpr ⟨ihA h.1, ihB h.2⟩

private lemma noLamNoApp_sub {𝒞 𝒱 : Type*} [Denumerable 𝒱] {T : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱}
    (hT : NoLamNoApp T) (hσ : ∀ u, NoLamNoApp (σ u)) : NoLamNoApp (sub T σ) := by
  induction T generalizing σ with
  | const _ => trivial
  | var u => exact hσ u
  | lam _ _ _ _ _ | app _ _ _ _ => nomatch hT
  | pi x _ _ ihA ihB =>
    rw [sub_pi]
    refine ⟨ihA hT.1 hσ, ihB hT.2 fun u ↦ ?_⟩
    by_cases h : u = x <;> simp [h, NoLamNoApp, hσ u]

private lemma noLamNoApp_of_sub_isRenaming {𝒞 𝒱 : Type*} [Denumerable 𝒱]
    {T : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱} (hρ : IsRenaming ρ) (h : NoLamNoApp (sub T ρ)) :
    NoLamNoApp T := by
  induction T generalizing ρ with
  | const _ | var _ => trivial
  | lam _ _ _ _ _ => rw [sub_lam] at h; nomatch h
  | app _ _ _ _ => rw [sub_app] at h; nomatch h
  | pi x _ _ ihA ihB =>
    rw [sub_pi] at h; exact ⟨ihA hρ h.1, ihB (isRenaming_updateSub_var hρ x _) h.2⟩

/-- Syntactic class of $\lambda$-terms in which every application argument satisfies `NoLamNoApp`,
ensuring that every $\beta$-contraction strictly decreases `appCount`. -/
private def IsControlledApp {𝒞 𝒱 : Type*} : Term 𝒞 𝒱 → Prop
  | .const _ => True
  | .var _ => True
  | .lam _ A M => IsControlledApp A ∧ IsControlledApp M
  | .pi _ A B => IsControlledApp A ∧ IsControlledApp B
  | .app M N => IsControlledApp M ∧ NoLamNoApp N

private lemma isControlledApp_of_noLamNoApp {𝒞 𝒱 : Type*} {T : Term 𝒞 𝒱}
    (h : NoLamNoApp T) : IsControlledApp T := by
  induction T with
  | const _ | var _ => trivial
  | lam _ _ _ _ _ | app _ _ _ _ => nomatch h
  | pi _ _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩

private lemma isControlledApp_sub {𝒞 𝒱 : Type*} [Denumerable 𝒱] {M : Term 𝒞 𝒱} {σ : Sub 𝒞 𝒱}
    (hM : IsControlledApp M) (hσ : ∀ u, NoLamNoApp (σ u)) : IsControlledApp (sub M σ) := by
  have upd : ∀ {τ : Sub 𝒞 𝒱}, (∀ u, NoLamNoApp (τ u)) →
      ∀ (x w u : 𝒱), NoLamNoApp (updateSub τ x (.var w) u) := fun hτ x w u ↦ by
    by_cases h : u = x <;> simp [h, NoLamNoApp, hτ u]
  induction M generalizing σ with
  | const _ => trivial
  | var u => exact isControlledApp_of_noLamNoApp (hσ u)
  | lam x _ _ ihA ihD => rw [sub_lam]; exact ⟨ihA hM.1 hσ, ihD hM.2 (upd hσ x _)⟩
  | pi x _ _ ihA ihB => rw [sub_pi]; exact ⟨ihA hM.1 hσ, ihB hM.2 (upd hσ x _)⟩
  | app _ _ ih₁ _ => exact ⟨ih₁ hM.1 hσ, noLamNoApp_sub hM.2 hσ⟩

private lemma isControlledApp_of_sub_isRenaming {𝒞 𝒱 : Type*} [Denumerable 𝒱]
    {M : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱} (hρ : IsRenaming ρ) (h : IsControlledApp (sub M ρ)) :
    IsControlledApp M := by
  induction M generalizing ρ with
  | const _ | var _ => trivial
  | lam x _ _ ihA ihD =>
    rw [sub_lam] at h; exact ⟨ihA hρ h.1, ihD (isRenaming_updateSub_var hρ x _) h.2⟩
  | pi x _ _ ihA ihB =>
    rw [sub_pi] at h; exact ⟨ihA hρ h.1, ihB (isRenaming_updateSub_var hρ x _) h.2⟩
  | app _ _ ih₁ _ => exact ⟨ih₁ hρ h.1, noLamNoApp_of_sub_isRenaming hρ h.2⟩

private lemma betaStep_isControlledApp_measure {𝒞 𝒱 : Type*} [Denumerable 𝒱]
    {M N : Term 𝒞 𝒱} (hM : IsControlledApp M) (hstep : BetaStep M N) :
    IsControlledApp N ∧ appCount N < appCount M := by
  induction M generalizing N with
  | const s => exact absurd hstep (not_betaStep_const s N)
  | var x => exact absurd hstep (not_betaStep_var x N)
  | lam _ _ _ ihA ihD =>
    rcases betaStep_lam_iff.mp hstep with ⟨_, rfl, hAA'⟩ | ⟨_, rfl, hDD'⟩
    · obtain ⟨hc, hlt⟩ := ihA hM.1 hAA'; exact ⟨⟨hc, hM.2⟩, by simp only [appCount]; omega⟩
    · obtain ⟨hc, hlt⟩ := ihD hM.2 hDD'; exact ⟨⟨hM.1, hc⟩, by simp only [appCount]; omega⟩
  | pi _ _ _ ihA ihB =>
    rcases betaStep_pi_iff.mp hstep with ⟨_, rfl, hAA'⟩ | ⟨_, rfl, hBB'⟩
    · obtain ⟨hc, hlt⟩ := ihA hM.1 hAA'; exact ⟨⟨hc, hM.2⟩, by simp only [appCount]; omega⟩
    · obtain ⟨hc, hlt⟩ := ihB hM.2 hBB'; exact ⟨⟨hM.1, hc⟩, by simp only [appCount]; omega⟩
  | app _ M₂ ih₁ _ =>
    rcases betaStep_app_iff.mp hstep with
      ⟨x, _, D, rfl, rfl⟩ | ⟨_, rfl, hM₁'⟩ | ⟨_, rfl, hM₂'⟩
    · have hσ_no : ∀ u, NoLamNoApp (updateSub idSub x M₂ u) := fun u ↦ by
        by_cases h : u = x
        · subst h; simpa using hM.2
        · simp [h, NoLamNoApp]
      rw [unarySub_def]
      refine ⟨isControlledApp_sub hM.1.2 hσ_no, ?_⟩
      rw [appCount_sub_of_zero D (fun u ↦ appCount_eq_zero_of_noLamNoApp (hσ_no u))]
      simp only [appCount]; omega
    · obtain ⟨hc, hlt⟩ := ih₁ hM.1 hM₁'; exact ⟨⟨hc, hM.2⟩, by simp only [appCount]; omega⟩
    · exact absurd hM₂' (isNormal_of_noLamNoApp hM.2)

private lemma weaklyNormalizing_of_isControlledApp_aux {𝒞 𝒱 : Type*} [Denumerable 𝒱] (n : ℕ) :
    ∀ {M : Term 𝒞 𝒱}, IsControlledApp M → appCount M ≤ n → WeaklyNormalizing M := by
  induction n with
  | zero =>
    intro _ hM hle
    exact .of_isNormal fun hs ↦ by have := (betaStep_isControlledApp_measure hM hs).2; omega
  | succ _ ih =>
    intro _ hM hle
    by_contra hwn
    refine hwn (.of_isNormal fun hstep ↦ ?_)
    obtain ⟨hN_ctrl, hN_lt⟩ := betaStep_isControlledApp_measure hM hstep
    exact hwn (.of_manyStepBeta (.single hstep) (ih hN_ctrl (by omega)))

private lemma weaklyNormalizing_of_isControlledApp {𝒞 𝒱 : Type*} [Denumerable 𝒱]
    {M : Term 𝒞 𝒱} (hM : IsControlledApp M) : WeaklyNormalizing M :=
  weaklyNormalizing_of_isControlledApp_aux (appCount M) hM le_rfl

/-- Syntactic type expressions of `impredicativeCorePTS` (inhabitants of sort `*`), generated from
type variables by impredicative quantification $\Pi[x : *] B$. -/
private inductive IsImpTypeExpr {𝒱 : Type*} : Term CubeSort 𝒱 → Prop
  | var (x : 𝒱) : IsImpTypeExpr (.var x)
  | pi (x : 𝒱) {B : Term CubeSort 𝒱} :
      IsImpTypeExpr B → IsImpTypeExpr (.pi x (.const .star) B)

private lemma not_isImpTypeExpr_const {𝒱 : Type*} (s : CubeSort) :
    ¬ IsImpTypeExpr (.const s : Term CubeSort 𝒱) := fun h ↦ nomatch h

private lemma isImpTypeExpr_pi_iff {𝒱 : Type*} {y : 𝒱} {A B : Term CubeSort 𝒱} :
    IsImpTypeExpr (.pi y A B) ↔ A = .const .star ∧ IsImpTypeExpr B := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ hA ▸ .pi y hB⟩
  generalize hP : Term.pi y A B = P at h
  cases h with
  | var _ => cases hP
  | pi _ hB => injection hP with _ hAeq hBeq; exact ⟨hAeq, hBeq.symm ▸ hB⟩

private lemma noLamNoApp_of_isImpTypeExpr {𝒱 : Type*} {T : Term CubeSort 𝒱}
    (h : IsImpTypeExpr T) : NoLamNoApp T := by
  induction h with
  | var _ => trivial
  | pi _ _ ih => exact ⟨trivial, ih⟩

private lemma isControlledApp_of_isImpTypeExpr {𝒱 : Type*} {T : Term CubeSort 𝒱}
    (h : IsImpTypeExpr T) : IsControlledApp T :=
  isControlledApp_of_noLamNoApp (noLamNoApp_of_isImpTypeExpr h)

private lemma not_betaConv_const_of_isImpTypeExpr {𝒱 : Type*} [Denumerable 𝒱]
    {T : Term CubeSort 𝒱} (h : IsImpTypeExpr T) (s : CubeSort) :
    ¬ BetaConv T (.const s) := by
  cases h with
  | var _ => exact not_betaConv_var_const
  | pi _ _ => exact not_betaConv_pi_const

private lemma isImpTypeExpr_sub {𝒱 : Type*} [Denumerable 𝒱]
    {T : Term CubeSort 𝒱} {σ : Sub CubeSort 𝒱}
    (hT : IsImpTypeExpr T) (hσ : ∀ u, IsImpTypeExpr (σ u)) : IsImpTypeExpr (sub T σ) := by
  induction hT generalizing σ with
  | var u => exact hσ u
  | pi x _ ih =>
    rw [sub_pi, sub_const]
    refine .pi _ (ih fun u ↦ ?_)
    by_cases h : u = x
    · subst h; simp only [updateSub_self]; exact .var _
    · simp only [updateSub_of_ne _ _ h]; exact hσ u

private lemma isImpTypeExpr_unarySub {𝒱 : Type*} [Denumerable 𝒱]
    {B N : Term CubeSort 𝒱} {x : 𝒱} (hB : IsImpTypeExpr B) (hN : IsImpTypeExpr N) :
    IsImpTypeExpr (unarySub B x N) := by
  rw [unarySub_def]
  refine isImpTypeExpr_sub hB fun u ↦ ?_
  by_cases h : u = x
  · subst h; simpa using hN
  · simp only [updateSub_of_ne _ _ h, idSub_apply]; exact .var u

private lemma eq_const_of_sub_eq_const_of_isRenaming {𝒞 𝒱 : Type*} [Denumerable 𝒱]
    {A : Term 𝒞 𝒱} {ρ : Sub 𝒞 𝒱} {s : 𝒞} (hρ : IsRenaming ρ) (h : sub A ρ = .const s) :
    A = .const s := by
  cases A with
  | const _ => simpa using h
  | var z => obtain ⟨y, hy⟩ := isRenaming_iff_exists_var.mp hρ z; simp [hy] at h
  | lam _ _ _ => simp [sub_lam] at h
  | pi _ _ _ => simp [sub_pi] at h
  | app _ _ => simp at h

private lemma isImpTypeExpr_of_sub_isRenaming {𝒱 : Type*} [Denumerable 𝒱]
    {T : Term CubeSort 𝒱} {ρ : Sub CubeSort 𝒱}
    (hρ : IsRenaming ρ) (h : IsImpTypeExpr (sub T ρ)) : IsImpTypeExpr T := by
  induction T generalizing ρ with
  | const _ => nomatch h
  | var x => exact .var x
  | lam _ _ _ _ _ => rw [sub_lam] at h; nomatch h
  | app _ _ _ _ => rw [sub_app] at h; nomatch h
  | pi x A _ _ ihB =>
    rw [sub_pi, isImpTypeExpr_pi_iff] at h
    exact (eq_const_of_sub_eq_const_of_isRenaming hρ h.1) ▸
      .pi x (ihB (isRenaming_updateSub_var hρ x _) h.2)

/-- Three-stratum classification of derivable judgments in `impredicativeCorePTS`: sort judgment
$* : \square$, impredicative type formation $T : *$, or controlled proof expression $M : T$. -/
private def ImpCoreHasTypeClass {𝒱 : Type*} (M A : Term CubeSort 𝒱) : Prop :=
  (M = .const .star ∧ A = .const .box) ∨
    (IsImpTypeExpr M ∧ A = .const .star) ∨
    (IsControlledApp M ∧ IsImpTypeExpr A)

private lemma impCore_sort_inv {𝒱 : Type*} {A₀ : Term CubeSort 𝒱}
    (ihA : ImpCoreHasTypeClass A₀ (.const .box)) : A₀ = .const .star := by
  rcases ihA with ⟨hA, _⟩ | ⟨_, hEq⟩ | ⟨_, hconst⟩
  · exact hA
  · cases hEq
  · exact absurd hconst (not_isImpTypeExpr_const _)

private lemma impCore_type_inv {𝒱 : Type*} {B₀ : Term CubeSort 𝒱}
    (ihB : ImpCoreHasTypeClass B₀ (.const .star)) : IsImpTypeExpr B₀ := by
  rcases ihB with ⟨_, hEq⟩ | ⟨hB, _⟩ | ⟨_, hconst⟩
  · cases hEq
  · exact hB
  · exact absurd hconst (not_isImpTypeExpr_const _)

private lemma impCore_const_inv {𝒱 : Type*} {B₀ : Term CubeSort 𝒱} {s₀ : CubeSort}
    (ihB : ImpCoreHasTypeClass B₀ (.const s₀)) : B₀ = .const .star ∨ IsImpTypeExpr B₀ := by
  rcases ihB with ⟨hB, _⟩ | ⟨hB, _⟩ | ⟨_, hconst⟩
  · exact Or.inl hB
  · exact Or.inr hB
  · exact absurd hconst (not_isImpTypeExpr_const _)

private lemma impCore_proof_inv {𝒱 : Type*} {M₀ B₀ : Term CubeSort 𝒱}
    (hB : IsImpTypeExpr B₀) (ihM : ImpCoreHasTypeClass M₀ B₀) : IsControlledApp M₀ := by
  rcases ihM with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨hM, _⟩
  · exact absurd (hEq ▸ hB) (not_isImpTypeExpr_const _)
  · exact absurd (hEq ▸ hB) (not_isImpTypeExpr_const _)
  · exact hM

private theorem impredicativeCorePTS_classification {𝒱 : Type*} [Denumerable 𝒱]
    {Γ : Ctx CubeSort 𝒱} {M A : Term CubeSort 𝒱}
    (h : HasType impredicativeCorePTS Γ M A) :
    ImpCoreHasTypeClass M A :=
  @HasType.rec CubeSort 𝒱 _ impredicativeCorePTS
    (fun Γ _ ↦ ∀ x T, (x, T) ∈ Γ → T = .const .star ∨ IsImpTypeExpr T)
    (fun _ M A _ ↦ ImpCoreHasTypeClass M A)
    (fun _ _ hmem ↦ nomatch hmem)
    (fun _ _ _ ihΓ ihA x T hmem ↦
      (List.mem_cons.mp hmem).elim (fun heq ↦ by cases heq; exact impCore_const_inv ihA)
        (ihΓ x T))
    (fun _ hax _ ↦ by
      rcases impredicativeCorePTS_ax.mp hax with ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩)
    (fun _ hmem ihΓ ↦
      (ihΓ _ _ hmem).elim (fun hEq ↦ hEq ▸ Or.inr (Or.inl ⟨.var _, rfl⟩))
        (fun hT ↦ Or.inr (Or.inr ⟨trivial, hT⟩)))
    (fun _ _ hrule _ ihA ihB ↦ by
      rcases impredicativeCorePTS_rule.mp hrule with ⟨rfl, rfl, rfl⟩
      obtain rfl := impCore_sort_inv ihA
      have hB_open := impCore_type_inv ihB
      rw [unarySub_def] at hB_open
      exact Or.inr (Or.inl ⟨.pi _ (isImpTypeExpr_of_sub_isRenaming
        isRenaming_updateSub_idSub hB_open), rfl⟩))
    (fun _ _ _ hrule _ _ ihA ihM ihB ↦ by
      rcases impredicativeCorePTS_rule.mp hrule with ⟨rfl, rfl, rfl⟩
      obtain rfl := impCore_sort_inv ihA
      have hB_open := impCore_type_inv ihB
      have hM_open := impCore_proof_inv hB_open ihM
      rw [unarySub_def] at hB_open hM_open
      exact Or.inr (Or.inr
        ⟨⟨trivial, isControlledApp_of_sub_isRenaming isRenaming_updateSub_idSub hM_open⟩,
         .pi _ (isImpTypeExpr_of_sub_isRenaming isRenaming_updateSub_idSub hB_open)⟩))
    (fun _ _ ihM ihN ↦ by
      rcases ihM with ⟨_, hEq⟩ | ⟨_, hEq⟩ | ⟨hM_ctrl, hPi⟩
      · cases hEq
      · cases hEq
      · obtain ⟨rfl, hB⟩ := isImpTypeExpr_pi_iff.mp hPi
        have hN := impCore_type_inv ihN
        exact Or.inr (Or.inr
          ⟨⟨hM_ctrl, noLamNoApp_of_isImpTypeExpr hN⟩, isImpTypeExpr_unarySub hB hN⟩))
    (fun _ _ hconv ihM ihB ↦ by
      rcases ihM with ⟨rfl, rfl⟩ | ⟨hM_ty, rfl⟩ | ⟨hM_ctrl, hA_ty⟩ <;>
        rcases impCore_const_inv ihB with rfl | hB_ty
      · cases betaConv_const_iff.mp hconv
      · exact absurd hconv.symm (not_betaConv_const_of_isImpTypeExpr hB_ty .box)
      · exact Or.inr (Or.inl ⟨hM_ty, rfl⟩)
      · exact absurd hconv.symm (not_betaConv_const_of_isImpTypeExpr hB_ty .star)
      · exact absurd hconv (not_betaConv_const_of_isImpTypeExpr hA_ty .star)
      · exact Or.inr (Or.inr ⟨hM_ctrl, hB_ty⟩))
    Γ M A h

/-- The minimal impredicative Pure Type System `impredicativeCorePTS` (with axiom $* : \square$ and
product rule $(\square, *, *)$) is unconditionally weakly normalizing in Lean with standard
axioms. -/
theorem normalizing_impredicativeCorePTS {𝒱 : Type*} [Denumerable 𝒱] :
    Normalizing (𝒱 := 𝒱) impredicativeCorePTS := by
  rw [normalizing_iff]
  intro _ M A hT
  rcases impredicativeCorePTS_classification hT with
      ⟨rfl, rfl⟩ | ⟨hM, rfl⟩ | ⟨hM, hA⟩
  · exact ⟨.of_isNormal (isNormal_const CubeSort.star),
      .of_isNormal (isNormal_const CubeSort.box)⟩
  · exact ⟨weaklyNormalizing_of_isControlledApp (isControlledApp_of_isImpTypeExpr hM),
      .of_isNormal (isNormal_const CubeSort.star)⟩
  · exact ⟨weaklyNormalizing_of_isControlledApp hM,
      weaklyNormalizing_of_isControlledApp (isControlledApp_of_isImpTypeExpr hA)⟩

/-- Unconditional logical consistency of `impredicativeCorePTS`: no $\lambda$-term inhabits
$\Pi[x : \mathsf{c}\ s] (\mathsf{v}\ x)$ in the empty context for any variable `x` and sort `s`. -/
theorem consistency_impredicativeCorePTS {𝒱 : Type*} [Denumerable 𝒱]
    {x : 𝒱} {s : CubeSort} :
    ¬ ∃ M, HasType impredicativeCorePTS ([] : Ctx CubeSort 𝒱) M (.pi x (.const s) (.var x)) :=
  consistency_of_normalizing normalizing_impredicativeCorePTS

/-- Pointwise form of logical consistency for `impredicativeCorePTS` at sort $*$: no closed term
`M` inhabits the impredicative falsehood proposition $\Pi[x : *] x$. -/
theorem not_hasType_impredicativeCorePTS_falsehood_star {𝒱 : Type*} [Denumerable 𝒱]
    (x : 𝒱) (M : Term CubeSort 𝒱) :
    ¬ HasType impredicativeCorePTS ([] : Ctx CubeSort 𝒱) M (.pi x (.const .star) (.var x)) :=
  fun h ↦ consistency_impredicativeCorePTS ⟨M, h⟩

private lemma hasType_impredicativeCorePTS_polyProp_nat :
    HasType impredicativeCorePTS ([] : Ctx CubeSort ℕ)
      (.pi 0 (.const .star) (.pi 1 (.const .star) (.var 0))) (.const .star) := by
  have h_s0 : HasType impredicativeCorePTS ([] : Ctx CubeSort ℕ) (.const .star) (.const .box) :=
    .sort .nil ⟨rfl, rfl⟩
  have h_c0 : ValidCtx impredicativeCorePTS [(0, .const .star)] := .cons .nil h_s0 (by simp)
  have h_s1 : HasType impredicativeCorePTS [(0, .const .star)] (.const .star) (.const .box) :=
    .sort h_c0 ⟨rfl, rfl⟩
  have h_c1 : ValidCtx impredicativeCorePTS [(1, .const .star), (0, .const .star)] :=
    .cons h_c0 h_s1 (by simp)
  have h_v0 : HasType impredicativeCorePTS [(1, .const .star), (0, .const .star)]
      (unarySub (.var 0) 1 (.var 1)) (.const .star) := by
    simpa using HasType.var h_c1 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h_pi : HasType impredicativeCorePTS [(0, .const .star)]
      (.pi 1 (.const .star) (.var 0)) (.const .star) :=
    .prod h_s1 h_v0 ⟨rfl, rfl, rfl⟩ (by simp)
  have h_open := hasType_of_alphaConv
    (unarySub_self_var_sub (.pi 1 (.const .star) (.var 0) : Term CubeSort ℕ) 0 ▸
      (alphaConv_sub_idSub _).symm) h_pi
  exact .prod h_s0 h_open ⟨rfl, rfl, rfl⟩ (by simp)

private lemma hasType_impredicativeCorePTS_betaRedex_nat :
    HasType impredicativeCorePTS [(1, .var 0), (0, .const .star)]
      (.app (.lam 2 (.const .star) (.var 1)) (.pi 3 (.const .star) (.var 3))) (.var 0) := by
  let Γ : Ctx CubeSort ℕ := [(1, .var 0), (0, .const .star)]
  have h_s0 : HasType impredicativeCorePTS ([] : Ctx CubeSort ℕ) (.const .star) (.const .box) :=
    .sort .nil ⟨rfl, rfl⟩
  have h_c0 : ValidCtx impredicativeCorePTS [(0, .const .star)] := .cons .nil h_s0 (by simp)
  have h_c1 : ValidCtx impredicativeCorePTS Γ :=
    .cons h_c0 (.var h_c0 List.mem_cons_self) (by simp)
  have h_sΓ : HasType impredicativeCorePTS Γ (.const .star) (.const .box) :=
    .sort h_c1 ⟨rfl, rfl⟩
  have h_c2 : ValidCtx impredicativeCorePTS ((2, .const .star) :: Γ) :=
    .cons h_c1 h_sΓ (by simp [Γ])
  have h_v1 : HasType impredicativeCorePTS ((2, .const .star) :: Γ)
      (unarySub (.var 1) 2 (.var 2)) (unarySub (.var 0) 2 (.var 2)) := by
    simpa using HasType.var h_c2 (List.mem_cons_of_mem _ List.mem_cons_self)
  have h_v0 : HasType impredicativeCorePTS ((2, .const .star) :: Γ)
      (unarySub (.var 0) 2 (.var 2)) (.const .star) := by
    simpa using HasType.var h_c2
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have h_lam : HasType impredicativeCorePTS Γ
      (.lam 2 (.const .star) (.var 1)) (.pi 2 (.const .star) (.var 0)) :=
    .abs h_sΓ h_v1 h_v0 ⟨rfl, rfl, rfl⟩ (by simp) (by simp)
  have h_arg := hasType_of_validCtx_subset (hasType_impredicativeCorePTS_falsehood 3) h_c1
    (fun _ hp ↦ nomatch hp)
  simpa using HasType.app h_lam h_arg

/-- Joint intended-domain non-vacuity witness for `impredicativeCorePTS` over `ℕ`-indexed variables,
simultaneously establishing weak normalization, well-sortedness of the impredicative falsehood type
$\Pi[0 : *]\, 0 : *$, uninhabitability of $\Pi[0 : *]\, 0$ in the empty context, formation of the
nontrivial polymorphic proposition $\Pi[0 : *]\, \Pi[1 : *]\, 0 : *$, and typability of the
nontrivial impredicative $\beta$-redex $(\lambda[2 : *]\, 1) \cdot (\Pi[3 : *]\, 3) : 0$. -/
theorem impredicativeCorePTS_joint_witness_nat :
    Normalizing (𝒱 := ℕ) impredicativeCorePTS ∧
    HasType impredicativeCorePTS ([] : Ctx CubeSort ℕ)
      (.pi 0 (.const .star) (.var 0)) (.const .star) ∧
    (¬ ∃ M, HasType impredicativeCorePTS ([] : Ctx CubeSort ℕ)
      M (.pi 0 (.const .star) (.var 0))) ∧
    HasType impredicativeCorePTS ([] : Ctx CubeSort ℕ)
      (.pi 0 (.const .star) (.pi 1 (.const .star) (.var 0))) (.const .star) ∧
    HasType impredicativeCorePTS [(1, .var 0), (0, .const .star)]
      (.app (.lam 2 (.const .star) (.var 1)) (.pi 3 (.const .star) (.var 3))) (.var 0) :=
  ⟨normalizing_impredicativeCorePTS,
   hasType_impredicativeCorePTS_falsehood 0,
   consistency_impredicativeCorePTS,
   hasType_impredicativeCorePTS_polyProp_nat,
   hasType_impredicativeCorePTS_betaRedex_nat⟩

end ImpredicativeCoreWitness

end Papers.arxiv_2607_20188
