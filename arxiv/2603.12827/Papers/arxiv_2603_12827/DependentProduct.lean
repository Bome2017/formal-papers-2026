module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunsong Yang, Simon Guilloud, Viktor
   Kunčak, "Are Dependent Types in Set Theory Feasible?", arXiv:2603.12827,
   https://arxiv.org/abs/2603.12827. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.ZFC.Basic

/-!
# Set-Theoretic Embedding of Dependent Products

Formalizes Section 2 (`Embedding of Dependent Product`, `main.tex:160-212`) and
Lemma `lem:pi-subtyping` (`main.tex:303-306`) of *Are Dependent Types in Set Theory Feasible?*
(`arXiv:2603.12827`) on Mathlib's canonical `ZFSet`.

## Main definitions

* `Papers.arxiv_2603_12827.abs`: Set-theoretic lambda abstraction
  `abs T L = {⟨x, L x⟩ | x ∈ T}`.
* `Papers.arxiv_2603_12827.app`: Set-theoretic function application
  `app t u = ε y, ⟨u, y⟩ ∈ t`.
* `Papers.arxiv_2603_12827.isFuncOn`: Functional-relation condition on a domain `T₁`.
* `Papers.arxiv_2603_12827.pi`: Dependent product type
  `Π(x : T₁). L x = {f ∈ 𝒫(T₁ × ⋃_{x ∈ T₁} L x) | isFuncOn T₁ f ∧ ∀ x ∈ T₁, app f x ∈ L x}`.
* `Papers.arxiv_2603_12827.arrow`: Non-dependent function space `A → B := pi A (fun _ ↦ B)`.
* `Papers.arxiv_2603_12827.PTSTerm` and `Papers.arxiv_2603_12827.embedTerm`: Syntax of pure type
  system terms and their semantic embedding into `ZFSet`.

## Main results

* `Papers.arxiv_2603_12827.beta_reduction`: Theorem ($\beta$-reduction, `main.tex:194-196`).
* `Papers.arxiv_2603_12827.tAbs_literal_false`: Counterexample to the literal printed statement
  of Theorem `thm:T_abs` (`main.tex:198-202`), which writes `abs(T₁)(L) ∈ Pi(T₁)(L)`.
* `Papers.arxiv_2603_12827.tAbs`: Repaired Theorem `thm:T_abs` (`main.tex:198-202`):
  if `∀ x ∈ T₁, F x ∈ L x`, then `abs T₁ F ∈ pi T₁ L`.
* `Papers.arxiv_2603_12827.tApp`: Theorem `thm:T_app` (`main.tex:204-208`).
* `Papers.arxiv_2603_12827.conversion`: Conversion rule (`main.tex:211`).
* `Papers.arxiv_2603_12827.pi_subtyping`: Lemma `lem:pi-subtyping` (`main.tex:303-306`).
* `Papers.arxiv_2603_12827.not_pi_contravariant`: Failure of domain contravariance in the
  set-theoretic interpretation (`main.tex:301`).
-/

public section

namespace Papers.arxiv_2603_12827

universe u

open ZFSet

/-- Set-theoretic abstraction `abs(T)(L) := {⟨x, L(x)⟩ | x ∈ T}` (`main.tex:178`). -/
noncomputable def abs (T : ZFSet.{u}) (L : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range (fun x : T ↦ ZFSet.pair x.1 (L x.1))

/-- Set-theoretic application `app(t)(u) := ε y. ⟨u, y⟩ ∈ t` (`main.tex:179`). -/
noncomputable def app (t u : ZFSet.{u}) : ZFSet.{u} :=
  Classical.epsilon (fun y : ZFSet.{u} ↦ ZFSet.pair u y ∈ t)

/-- Functional-relation condition `isFunc(f)` on domain `T₁`: every `x ∈ T₁` has a unique image
`y` with `⟨x, y⟩ ∈ f` (`main.tex:190`). -/
def isFuncOn (T₁ f : ZFSet.{u}) : Prop :=
  ∀ x ∈ T₁, ∃! y : ZFSet.{u}, ZFSet.pair x y ∈ f

/-- Dependent product set `Pi(T₁)(L) := {f ∈ 𝒫(T₁ × ⋃_{x ∈ T₁} L x) | isFuncOn T₁ f ∧
∀ x ∈ T₁, app f x ∈ L x}` (`main.tex:180-184`). -/
noncomputable def pi (T₁ : ZFSet.{u}) (L : ZFSet.{u} → ZFSet.{u}) : ZFSet.{u} :=
  (ZFSet.powerset (ZFSet.prod T₁ (ZFSet.iUnion (fun x : T₁ ↦ L x.1)))).sep
    (fun f ↦ isFuncOn T₁ f ∧ ∀ x ∈ T₁, app f x ∈ L x)

/-- Non-dependent function space `A → B := Pi(A)(fun _ ↦ B)` (`main.tex:339`). -/
noncomputable def arrow (A B : ZFSet.{u}) : ZFSet.{u} :=
  pi A (fun _ ↦ B)

/-- `pi A (fun _ ↦ B)` equals the non-dependent function space `arrow A B`. -/
theorem pi_const (A B : ZFSet.{u}) : pi A (fun _ ↦ B) = arrow A B := by
  rfl

/-- Every dependent product `pi T₁ L` is a subset of `𝒫(T₁ × ⋃_{x ∈ T₁} L x)`. -/
theorem pi_subset_powerset_prod (T₁ : ZFSet.{u}) (L : ZFSet.{u} → ZFSet.{u}) :
    pi T₁ L ⊆ (ZFSet.prod T₁ (ZFSet.iUnion (fun x : T₁ ↦ L x.1))).powerset :=
  ZFSet.sep_subset

/-- Membership characterization for `abs T L`. -/
theorem mem_abs {T z : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}} :
    z ∈ abs T L ↔ ∃ x ∈ T, ZFSet.pair x (L x) = z := by
  simp only [abs, ZFSet.mem_range, Subtype.exists, exists_prop]

/-- A Kuratowski pair `⟨x, y⟩` lies in `abs T L` iff `x ∈ T` and `y = L x`. -/
theorem pair_mem_abs {T x y : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}} :
    ZFSet.pair x y ∈ abs T L ↔ x ∈ T ∧ L x = y := by
  rw [mem_abs]
  constructor
  · rintro ⟨x', hx', hpair⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hpair
    exact ⟨hx', rfl⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Congruence of `abs` under pointwise equality on `T`. -/
theorem abs_congr {T : ZFSet.{u}} {F G : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x ∈ T, F x = G x) : abs T F = abs T G := by
  ext z
  simp only [mem_abs]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [h x hx]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by rw [h x hx]⟩

/-- If there exists `y` with `⟨u, y⟩ ∈ t`, then `⟨u, app t u⟩ ∈ t`. -/
theorem pair_app_mem_of_exists {t u : ZFSet.{u}}
    (h : ∃ y : ZFSet.{u}, ZFSet.pair u y ∈ t) : ZFSet.pair u (app t u) ∈ t :=
  Classical.epsilon_spec h

/-- If `y` is the unique value with `⟨u, y⟩ ∈ t`, then `app t u = y`. -/
theorem app_eq_of_unique {t u y : ZFSet.{u}} (hy : ZFSet.pair u y ∈ t)
    (huniq : ∀ y' : ZFSet.{u}, ZFSet.pair u y' ∈ t → y' = y) : app t u = y :=
  huniq (app t u) (pair_app_mem_of_exists ⟨y, hy⟩)

/-- Membership characterization for `pi T₁ L`. -/
theorem mem_pi {T₁ f : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}} :
    f ∈ pi T₁ L ↔
      f ⊆ ZFSet.prod T₁ (ZFSet.iUnion (fun x : T₁ ↦ L x.1)) ∧
      isFuncOn T₁ f ∧
      ∀ x ∈ T₁, app f x ∈ L x := by
  simp only [pi, ZFSet.mem_sep, ZFSet.mem_powerset]

/-- Membership in `pi T₁ L` expressed using Mathlib's `ZFSet.IsFunc`. -/
theorem mem_pi_iff_isFunc {T₁ f : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}} :
    f ∈ pi T₁ L ↔
      ZFSet.IsFunc T₁ (ZFSet.iUnion (fun x : T₁ ↦ L x.1)) f ∧
      ∀ x ∈ T₁, app f x ∈ L x := by
  rw [mem_pi, ZFSet.IsFunc, isFuncOn, and_assoc]

/-- Congruence of `pi` under pointwise equality on `T₁`. -/
theorem pi_congr {T₁ : ZFSet.{u}} {L L' : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x ∈ T₁, L x = L' x) : pi T₁ L = pi T₁ L' := by
  have hunion : ZFSet.iUnion (fun x : T₁ ↦ L x.1) = ZFSet.iUnion (fun x : T₁ ↦ L' x.1) := by
    ext z
    simp only [ZFSet.mem_iUnion, Subtype.exists]
    constructor <;> rintro ⟨x, hx, hz⟩
    · exact ⟨x, hx, h x hx ▸ hz⟩
    · exact ⟨x, hx, (h x hx).symm ▸ hz⟩
  ext f
  rw [mem_pi, mem_pi, hunion]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor <;> intro hf x hx
  · exact h x hx ▸ hf x hx
  · exact (h x hx).symm ▸ hf x hx

/-- For any `f ∈ pi T₁ L` and `x ∈ T₁`, the pair `⟨x, app f x⟩` belongs to `f`. -/
theorem pair_app_mem_of_mem_pi {T₁ f x : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈ pi T₁ L) (hx : x ∈ T₁) : ZFSet.pair x (app f x) ∈ f := by
  obtain ⟨_, hfunc, _⟩ := mem_pi.mp hf
  obtain ⟨y, hy, _⟩ := hfunc x hx
  exact pair_app_mem_of_exists ⟨y, hy⟩

/-- Every element `f ∈ pi T₁ L` equals the graph `abs T₁ (app f)`. -/
theorem eq_abs_app_of_mem_pi {T₁ f : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈ pi T₁ L) : f = abs T₁ (app f) := by
  obtain ⟨hsub, hfunc, _⟩ := mem_pi.mp hf
  ext z
  rw [mem_abs]
  constructor
  · intro hz
    obtain ⟨x, hx, y, _, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
    obtain ⟨y₀, hy₀, huniq⟩ := hfunc x hx
    have hy_eq : y = app f x := by
      rw [huniq y hz, app_eq_of_unique hy₀ huniq]
    exact ⟨x, hx, hy_eq ▸ rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact pair_app_mem_of_mem_pi hf hx

/-- Function extensionality for dependent functions in `pi T₁ L`. -/
theorem pi_ext {T₁ f g : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈ pi T₁ L) (hg : g ∈ pi T₁ L)
    (h : ∀ x ∈ T₁, app f x = app g x) : f = g := by
  rw [eq_abs_app_of_mem_pi hf, eq_abs_app_of_mem_pi hg]
  exact abs_congr h

/-- The non-dependent function space `arrow A B` coincides with Mathlib's `ZFSet.funs A B`. -/
theorem arrow_eq_funs (A B : ZFSet.{u}) : arrow A B = ZFSet.funs A B := by
  ext f
  rw [arrow, mem_pi, ZFSet.mem_funs, ZFSet.IsFunc]
  constructor
  · rintro ⟨hsub, hfunc, happ⟩
    refine ⟨fun z hz ↦ ?_, hfunc⟩
    obtain ⟨a, ha, _, _, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
    obtain ⟨y₀, hy₀, huniq⟩ := hfunc a ha
    have hy : app f a ∈ B := happ a ha
    have heq : app f a = _ := (huniq (app f a) (pair_app_mem_of_exists ⟨y₀, hy₀⟩)).trans
      (huniq _ hz).symm
    exact ZFSet.pair_mem_prod.mpr ⟨ha, heq ▸ hy⟩
  · rintro ⟨hsub, hfunc⟩
    refine ⟨fun z hz ↦ ?_, hfunc, fun x hx ↦ ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
      refine ZFSet.pair_mem_prod.mpr ⟨ha, ZFSet.mem_iUnion.mpr ⟨⟨a, ha⟩, hb⟩⟩
    · obtain ⟨y₀, hy₀, _⟩ := hfunc x hx
      exact (ZFSet.pair_mem_prod.mp (hsub (pair_app_mem_of_exists ⟨y₀, hy₀⟩))).2

/-- Theorem ($\beta$-reduction, `main.tex:194-196`):
if `t ∈ T`, then `app (abs T L) t = L t`. -/
theorem beta_reduction {T t : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}}
    (ht : t ∈ T) : app (abs T L) t = L t := by
  refine app_eq_of_unique (pair_mem_abs.mpr ⟨ht, rfl⟩) ?_
  intro y hy
  exact (pair_mem_abs.mp hy).2.symm

/-- Any nonempty abstraction `abs T₁ L` cannot inhabit `pi T₁ L`, because `beta_reduction`
would produce a self-membership `L x ∈ L x`, contradicting regularity (`ZFSet.mem_irrefl`). -/
theorem abs_notMem_pi_self {T₁ : ZFSet.{u}} (hT₁ : T₁.Nonempty)
    (L : ZFSet.{u} → ZFSet.{u}) : abs T₁ L ∉ pi T₁ L := by
  intro hmem
  obtain ⟨x, hx⟩ := hT₁
  have happ : app (abs T₁ L) x ∈ L x := (mem_pi.mp hmem).2.2 x hx
  rw [beta_reduction hx] at happ
  exact ZFSet.mem_irrefl (L x) happ

/-- Counterexample to the literal printed statement of Theorem `thm:T_abs` (`main.tex:198-202`),
which states: if `∀ x ∈ T₁, u ∈ L x` then `abs T₁ L ∈ pi T₁ L`. On `T₁ = {∅}`, `u = ∅`, and
`L = fun _ ↦ {∅}`, the hypothesis holds while the conclusion fails by regularity. -/
theorem tAbs_literal_false :
    ∃ (T₁ u : ZFSet.{u}) (L : ZFSet.{u} → ZFSet.{u}),
      (∀ x ∈ T₁, u ∈ L x) ∧ abs T₁ L ∉ pi T₁ L := by
  refine ⟨{∅}, ∅, fun _ ↦ {∅}, fun _ _ ↦ ZFSet.mem_singleton.mpr rfl, ?_⟩
  exact abs_notMem_pi_self (ZFSet.singleton_nonempty ∅) _

/-- Theorem `thm:T_abs` (repaired, `main.tex:198-202`):
if `∀ x ∈ T₁, F x ∈ L x`, then `abs T₁ F ∈ pi T₁ L`. -/
theorem tAbs {T₁ : ZFSet.{u}} {F L : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x ∈ T₁, F x ∈ L x) : abs T₁ F ∈ pi T₁ L := by
  rw [mem_pi]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_abs.mp hz
    exact ZFSet.pair_mem_prod.mpr ⟨hx, ZFSet.mem_iUnion.mpr ⟨⟨x, hx⟩, h x hx⟩⟩
  · intro x hx
    refine ⟨F x, pair_mem_abs.mpr ⟨hx, rfl⟩, fun y hy ↦ ?_⟩
    exact (pair_mem_abs.mp hy).2.symm
  · intro x hx
    rw [beta_reduction hx]
    exact h x hx

/-- Constant-body specialization of Theorem `thm:T_abs`:
if `∀ x ∈ T₁, u ∈ L x`, then `abs T₁ (fun _ ↦ u) ∈ pi T₁ L`. -/
theorem tAbs_const {T₁ u : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x ∈ T₁, u ∈ L x) : abs T₁ (fun _ ↦ u) ∈ pi T₁ L :=
  tAbs h

/-- Theorem `thm:T_app` (`main.tex:204-208`):
if `f ∈ pi T₁ L` and `u ∈ T₁`, then `app f u ∈ L u`. -/
theorem tApp {T₁ f u : ZFSet.{u}} {L : ZFSet.{u} → ZFSet.{u}}
    (hf : f ∈ pi T₁ L) (hu : u ∈ T₁) : app f u ∈ L u :=
  (mem_pi.mp hf).2.2 u hu

/-- Non-dependent specialization of `tAbs` for `arrow A B`. -/
theorem tAbs_arrow {A B : ZFSet.{u}} {F : ZFSet.{u} → ZFSet.{u}}
    (h : ∀ x ∈ A, F x ∈ B) : abs A F ∈ arrow A B := by
  rw [← pi_const]
  exact tAbs h

/-- Non-dependent specialization of `tApp` for `arrow A B`. -/
theorem tApp_arrow {A B f u : ZFSet.{u}}
    (hf : f ∈ arrow A B) (hu : u ∈ A) : app f u ∈ B := by
  rw [← pi_const] at hf
  exact tApp hf hu

/-- Function extensionality for non-dependent functions in `arrow A B`. -/
theorem arrow_ext {A B f g : ZFSet.{u}}
    (hf : f ∈ arrow A B) (hg : g ∈ arrow A B)
    (h : ∀ x ∈ A, app f x = app g x) : f = g := by
  rw [← pi_const] at hf hg
  exact pi_ext hf hg h

/-- Conversion rule (`main.tex:211`): equal sets have the same inhabitants. -/
theorem conversion {A B t : ZFSet.{u}} (hAB : A = B) (ht : t ∈ A) : t ∈ B :=
  hAB ▸ ht

/-- Lemma `lem:pi-subtyping` (`main.tex:303-306`, invariant domain, covariant codomain):
if `T₁ = T₁'` and `∀ x ∈ T₁, T₂ x ⊆ T₂' x`, then `pi T₁ T₂ ⊆ pi T₁' T₂'`. -/
theorem pi_subtyping {T₁ T₁' : ZFSet.{u}} {T₂ T₂' : ZFSet.{u} → ZFSet.{u}}
    (hdom : T₁ = T₁') (hcod : ∀ x ∈ T₁, T₂ x ⊆ T₂' x) :
    pi T₁ T₂ ⊆ pi T₁' T₂' := by
  subst hdom
  intro f hf
  obtain ⟨hsub, hfunc, happ⟩ := mem_pi.mp hf
  rw [mem_pi]
  refine ⟨?_, hfunc, fun x hx ↦ hcod x hx (happ x hx)⟩
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.mp (hsub hz)
  obtain ⟨⟨x', hx'⟩, hy'⟩ := ZFSet.mem_iUnion.mp hy
  exact ZFSet.pair_mem_prod.mpr
    ⟨hx, ZFSet.mem_iUnion.mpr ⟨⟨x', hx'⟩, hcod x' hx' hy'⟩⟩

/-- Failure of domain contravariance in the set-theoretic interpretation (`main.tex:301`):
if `A' ⊂ A` and `B` is nonempty, then `arrow A B` is not a subset of `arrow A' B`. -/
theorem not_pi_contravariant {A A' B : ZFSet.{u}}
    (hssub : A' ⊂ A) (hB : B.Nonempty) : ¬ arrow A B ⊆ arrow A' B := by
  intro hsub
  obtain ⟨b, hb⟩ := hB
  obtain ⟨a, haA, haA'⟩ := Set.exists_of_ssubset (show (A' : Set ZFSet) ⊂ (A : Set ZFSet) by
    rw [Set.ssubset_iff_subset_ne]
    refine ⟨ZFSet.coe_subset_coe.mpr hssub.1, fun heq ↦ hssub.2 ?_⟩
    exact ZFSet.coe_subset_coe.mp heq.symm.subset)
  have hf : abs A (fun _ ↦ b) ∈ arrow A B := tAbs fun _ _ ↦ hb
  have hf' : abs A (fun _ ↦ b) ∈ arrow A' B := hsub hf
  have hpair : ZFSet.pair a b ∈ abs A (fun _ ↦ b) := pair_mem_abs.mpr ⟨haA, rfl⟩
  have hprod := (mem_pi.mp hf').1 hpair
  exact haA' (ZFSet.pair_mem_prod.mp hprod).1

/-- Pure type system term syntax (`main.tex:166-174`) parameterized by variable and constant
types `Var` and `Const`. -/
inductive PTSTerm (Var : Type*) (Const : Type*) where
  /-- A variable `x`. -/
  | var (x : Var)
  /-- A constant symbol `c`. -/
  | const (c : Const)
  /-- Dependent abstraction `λ x : T. u`. -/
  | lam (x : Var) (dom : PTSTerm Var Const) (body : PTSTerm Var Const)
  /-- Application `t u`. -/
  | app (fn arg : PTSTerm Var Const)
  /-- Dependent product `Π x : T₁. T₂`. -/
  | pi (x : Var) (dom : PTSTerm Var Const) (cod : PTSTerm Var Const)

/-- Semantic embedding of `PTSTerm` into `ZFSet` (`main.tex:166-174`) given variable
assignment `ρ` and constant interpretation `σ`. -/
noncomputable def embedTerm {Var Const : Type*}
    (ρ : Var → ZFSet.{u}) (σ : Const → ZFSet.{u}) : PTSTerm Var Const → ZFSet.{u}
  | .var x => ρ x
  | .const c => σ c
  | .lam x dom body =>
      abs (embedTerm ρ σ dom) (fun v ↦
        embedTerm (fun y ↦ @ite _ (y = x) (Classical.propDecidable _) v (ρ y)) σ body)
  | .app fn arg =>
      app (embedTerm ρ σ fn) (embedTerm ρ σ arg)
  | .pi x dom cod =>
      pi (embedTerm ρ σ dom) (fun v ↦
        embedTerm (fun y ↦ @ite _ (y = x) (Classical.propDecidable _) v (ρ y)) σ cod)

@[simp]
theorem embedTerm_var {Var Const : Type*} (ρ : Var → ZFSet.{u}) (σ : Const → ZFSet.{u})
    (x : Var) : embedTerm ρ σ (.var x) = ρ x := by
  rfl

@[simp]
theorem embedTerm_const {Var Const : Type*} (ρ : Var → ZFSet.{u}) (σ : Const → ZFSet.{u})
    (c : Const) : embedTerm ρ σ (.const c) = σ c := by
  rfl

@[simp]
theorem embedTerm_app {Var Const : Type*} (ρ : Var → ZFSet.{u}) (σ : Const → ZFSet.{u})
    (fn arg : PTSTerm Var Const) :
    embedTerm ρ σ (.app fn arg) = app (embedTerm ρ σ fn) (embedTerm ρ σ arg) := by
  rfl

/-- Syntactic $\beta$-reduction for embedded `PTSTerm` abstractions (`main.tex:170-171`,
`main.tex:194-196`). -/
theorem embedTerm_beta {Var Const : Type*} (ρ : Var → ZFSet.{u}) (σ : Const → ZFSet.{u})
    (x : Var) (dom body arg : PTSTerm Var Const)
    (harg : embedTerm ρ σ arg ∈ embedTerm ρ σ dom) :
    embedTerm ρ σ (.app (.lam x dom body) arg) =
      embedTerm (fun y ↦ @ite _ (y = x) (Classical.propDecidable _) (embedTerm ρ σ arg) (ρ y))
        σ body :=
  beta_reduction harg

/-- Syntactic $T_{\mathrm{abs}}$ rule for embedded `PTSTerm` terms (`main.tex:198-202`). -/
theorem embedTerm_tAbs {Var Const : Type*} (ρ : Var → ZFSet.{u}) (σ : Const → ZFSet.{u})
    (x : Var) (dom body cod : PTSTerm Var Const)
    (h : ∀ v ∈ embedTerm ρ σ dom,
      embedTerm (fun y ↦ @ite _ (y = x) (Classical.propDecidable _) v (ρ y)) σ body ∈
      embedTerm (fun y ↦ @ite _ (y = x) (Classical.propDecidable _) v (ρ y)) σ cod) :
    embedTerm ρ σ (.lam x dom body) ∈ embedTerm ρ σ (.pi x dom cod) :=
  tAbs h

/-- Syntactic $T_{\mathrm{app}}$ rule for embedded `PTSTerm` terms (`main.tex:204-208`). -/
theorem embedTerm_tApp {Var Const : Type*} (ρ : Var → ZFSet.{u}) (σ : Const → ZFSet.{u})
    (x : Var) (fn arg dom cod : PTSTerm Var Const)
    (hfn : embedTerm ρ σ fn ∈ embedTerm ρ σ (.pi x dom cod))
    (harg : embedTerm ρ σ arg ∈ embedTerm ρ σ dom) :
    embedTerm ρ σ (.app fn arg) ∈
      embedTerm (fun y ↦ @ite _ (y = x) (Classical.propDecidable _) (embedTerm ρ σ arg) (ρ y))
        σ cod :=
  tApp hfn harg

/-- Non-degenerate joint-hypothesis witness for `beta_reduction`, `tAbs`, `tApp`, and
`pi_subtyping` on the 2-element domain `{∅, {∅}}` with a genuinely dependent codomain family. -/
theorem dependentProduct_nonvacuity :
    ∃ (T₁ t : ZFSet.{u}) (F L L' : ZFSet.{u} → ZFSet.{u}),
      t ∈ T₁ ∧
      (∀ x ∈ T₁, F x ∈ L x) ∧
      (∀ x ∈ T₁, L x ⊆ L' x) ∧
      app (abs T₁ F) t = F t ∧
      abs T₁ F ∈ pi T₁ L ∧
      app (abs T₁ F) t ∈ L t ∧
      pi T₁ L ⊆ pi T₁ L' := by
  let T₁ : ZFSet.{u} := {∅, {∅}}
  let F : ZFSet.{u} → ZFSet.{u} := fun x ↦ x
  let L : ZFSet.{u} → ZFSet.{u} := fun x ↦ {x}
  let L' : ZFSet.{u} → ZFSet.{u} := fun x ↦ {∅, x}
  have ht : ({∅} : ZFSet.{u}) ∈ T₁ := by
    simp only [T₁, ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_true]
  have hF : ∀ x ∈ T₁, F x ∈ L x := fun x _ ↦ ZFSet.mem_singleton.mpr rfl
  have hsub : ∀ x ∈ T₁, L x ⊆ L' x := fun x _ z hz ↦ by
    rw [ZFSet.mem_singleton] at hz
    subst hz
    simp only [L', ZFSet.mem_insert_iff, ZFSet.mem_singleton, or_true]
  exact ⟨T₁, {∅}, F, L, L', ht, hF, hsub,
    beta_reduction ht, tAbs hF, tApp (tAbs hF) ht, pi_subtyping rfl hsub⟩

end Papers.arxiv_2603_12827
