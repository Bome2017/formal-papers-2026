module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihály Petreczky, Juan-Pablo Ortega,
   Florian Rossmannek, Bálint Daróczy, "Stability of input-output maps and their minimal
   realizations in state-linear, state-affine, LPV, and linear switched systems",
   arXiv:2607.03849, https://arxiv.org/abs/2607.03849. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Papers.arxiv_2607_03849.StateSpace

/-!
# State-Affine Systems and Realization Theory

Formalizes discrete-time state-affine systems (SASs), the differenced response family `assocΨ`,
the reduction to state-linear systems (SLSs) via `SAS.assocSLS` and `sasOfSLS`, and the
realization, affine-reachability, observability, minimality, and affine isomorphism theorems.

## Main declarations

- `Papers.arxiv_2607_03849.SAS`, `Papers.arxiv_2607_03849.assocΨ`, `assocΨ_def`:
  state-affine systems and differenced state-output response families.
- `Papers.arxiv_2607_03849.SAS.toSSR`, `Papers.arxiv_2607_03849.SAS.Realizes`,
  `Papers.arxiv_2607_03849.SAS.IsMinimal`, `Papers.arxiv_2607_03849.SAS.IsIsomorphic`:
  SSR view, realization, minimality, and affine isomorphism.
- `Papers.arxiv_2607_03849.SAS.assocSLS`, `Papers.arxiv_2607_03849.sasOfSLS`:
  bidirectional reduction between SASs and SLSs.
- `Papers.arxiv_2607_03849.realizes_sas_iff_finite_hankelSpace`,
  `Papers.arxiv_2607_03849.minimal_sas_dim_eq_hankelRank`,
  `Papers.arxiv_2607_03849.isMinimal_sas_iff`,
  `Papers.arxiv_2607_03849.minimal_sas_isomorphic`: SAS realization and minimality theory.

## Source correspondence

Corresponds to Section 2.1 and Section 4.1 of
`arXiv:2607.03849`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_03849

noncomputable section

open scoped Matrix

/-! ### 1. State-Affine Systems and Associated State-Linear Systems -/

/-- State-affine system (SAS) `x(t+1) = A_{u(t)} x(t) + b_{u(t)}`, `x(0) = x₀`,
`y(t) = C x(t) + d` over input alphabet `U`, state dimension `n`, and output dimension `ny`. -/
@[ext]
structure SAS (U : Type*) (n ny : ℕ) where
  /-- State-transition matrix family `{A_u}_{u ∈ U}`. -/
  A : U → Matrix (Fin n) (Fin n) ℝ
  /-- Affine drift vector family `{b_u}_{u ∈ U}`. -/
  b : U → (Fin n → ℝ)
  /-- Singleton initial state `x₀ ∈ ℝ^n`. -/
  x₀ : Fin n → ℝ
  /-- Readout matrix `C ∈ ℝ^{n_y × n}`. -/
  C : Matrix (Fin ny) (Fin n) ℝ
  /-- Readout offset `d ∈ ℝ^{n_y}`. -/
  d : Fin ny → ℝ

/-- Differenced response family `assocΨ H u w = H (u :: w) - H w` of an SO response map `H`. -/
def assocΨ {U : Type*} {ny : ℕ} (H : List U → Fin ny → ℝ) : U → List U → Fin ny → ℝ :=
  fun u w ↦ H (u :: w) - H w

/-- Unfolded definition of `assocΨ`. -/
theorem assocΨ_def {U : Type*} {ny : ℕ} (H : List U → Fin ny → ℝ) :
    assocΨ H = fun u w ↦ H (u :: w) - H w := by rfl

@[simp, grind =]
theorem assocΨ_apply {U : Type*} {ny : ℕ} (H : List U → Fin ny → ℝ) (u : U) (w : List U) :
    assocΨ H u w = H (u :: w) - H w := by rfl

namespace SAS

variable {U : Type*} {n ny : ℕ}

/-- View a SAS as an SSR over `Unit` initial-state index. -/
def toSSR (S : SAS U n ny) : SSR U n ny Unit where
  f x u := S.A u *ᵥ x + S.b u; B _ := S.x₀; h x _ := S.C *ᵥ x + S.d

@[simp, grind =] theorem toSSR_f (S : SAS U n ny) (x : Fin n → ℝ) (u : U) :
    S.toSSR.f x u = S.A u *ᵥ x + S.b u := by rfl
@[simp, grind =] theorem toSSR_B (S : SAS U n ny) (j : Unit) : S.toSSR.B j = S.x₀ := by rfl
@[simp, grind =] theorem toSSR_h (S : SAS U n ny) (x : Fin n → ℝ) (u : U) :
    S.toSSR.h x u = S.C *ᵥ x + S.d := by rfl

/-- The SSR view of a SAS is always state-output. -/
theorem toSSR_isStateOutput (S : SAS U n ny) : S.toSSR.IsStateOutput := fun _ _ _ ↦ rfl

/-- Difference of two trajectories of a SAS satisfies `x_Σ(x, v) - x_Σ(y, v) = A_v (x - y)`. -/
theorem toSSR_state_sub (S : SAS U n ny) (x y : Fin n → ℝ) (v : List U) :
    S.toSSR.state x v - S.toSSR.state y v = wordProd S.A v *ᵥ (x - y) := by
  induction v generalizing x y with
  | nil => simp [wordProd_nil]
  | cons u v ih =>
    rw [SSR.state_cons, SSR.state_cons, toSSR_f, toSSR_f, ih]
    have hdiff : (S.A u *ᵥ x + S.b u) - (S.A u *ᵥ y + S.b u) = S.A u *ᵥ (x - y) := by
      rw [Matrix.mulVec_sub]; abel
    rw [hdiff, wordProd_cons, Matrix.mulVec_mulVec]

/-- One-step prefix difference `x_Σ(x₀, uv) - x_Σ(x₀, v) = A_v (A_u x₀ + b_u - x₀)`. -/
theorem toSSR_state_cons_sub (S : SAS U n ny) (u : U) (v : List U) :
    S.toSSR.state S.x₀ (u :: v) - S.toSSR.state S.x₀ v =
      wordProd S.A v *ᵥ (S.A u *ᵥ S.x₀ + S.b u - S.x₀) := by
  rw [SSR.state_cons, toSSR_f]
  exact S.toSSR_state_sub (S.A u *ᵥ S.x₀ + S.b u) S.x₀ v

/-- Realization of an SO response map `H : U* → ℝ^{n_y}` by a SAS:
`H w = C x_Σ(x₀, w) + d` for all `w ∈ U*`. -/
def Realizes (S : SAS U n ny) (H : List U → Fin ny → ℝ) : Prop :=
  ∀ w : List U, H w = S.C *ᵥ S.toSSR.state S.x₀ w + S.d

/-- Unfolded definition of `SAS.Realizes`. -/
theorem realizes_def (S : SAS U n ny) (H : List U → Fin ny → ℝ) :
    S.Realizes H ↔ ∀ w : List U, H w = S.C *ᵥ S.toSSR.state S.x₀ w + S.d := Iff.rfl

/-- A SAS realizes `H` iff its SSR view SO-realizes `fun _ ↦ H` (for nonempty `U`). -/
theorem realizes_iff_toSSR_realizesSO [Nonempty U] (S : SAS U n ny)
    (H : List U → Fin ny → ℝ) : S.Realizes H ↔ S.toSSR.RealizesSO (fun _ ↦ H) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›; rw [SSR.realizesSO_def, realizes_def]
  exact ⟨fun h ↦ ⟨S.toSSR_isStateOutput, fun _ w ↦ ⟨u₀, by simpa using h w⟩⟩,
    fun ⟨_, h⟩ w ↦ by obtain ⟨u, hu⟩ := h () w; simpa using hu⟩

/-- Associated SLS `R_Σ = ({A_u}, {A_u x₀ + b_u - x₀}_{u ∈ U}, C)` of a SAS `Σ`. -/
def assocSLS (S : SAS U n ny) : SLS U n ny U where
  A := S.A; B u := S.A u *ᵥ S.x₀ + S.b u - S.x₀; C := S.C

/-- Function-level equality between `S.assocSLS.A` and `S.A`. -/
theorem assocSLS_A_eq (S : SAS U n ny) : S.assocSLS.A = S.A := by rfl

@[simp, grind =] theorem assocSLS_A (S : SAS U n ny) (u : U) : S.assocSLS.A u = S.A u := by rfl
@[simp, grind =] theorem assocSLS_B (S : SAS U n ny) (u : U) :
    S.assocSLS.B u = S.A u *ᵥ S.x₀ + S.b u - S.x₀ := by rfl
@[simp, grind =] theorem assocSLS_C (S : SAS U n ny) : S.assocSLS.C = S.C := by rfl

/-- Minimality of a SAS realization `Σ` of `H`. -/
def IsMinimal (S : SAS U n ny) (H : List U → Fin ny → ℝ) : Prop :=
  S.Realizes H ∧ ∀ {n' : ℕ} (S' : SAS U n' ny), S'.Realizes H → n ≤ n'

/-- Unfolded definition of `SAS.IsMinimal`. -/
theorem isMinimal_def (S : SAS U n ny) (H : List U → Fin ny → ℝ) :
    S.IsMinimal H ↔ S.Realizes H ∧ ∀ {n' : ℕ} (S' : SAS U n' ny), S'.Realizes H → n ≤ n' := Iff.rfl

/-- Affine isomorphism between two SASs of dimension `n`. -/
def IsIsomorphic (S₁ S₂ : SAS U n ny) : Prop :=
  ∃ T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
    (∀ x u, T (S₁.toSSR.f x u) = S₂.toSSR.f (T x) u) ∧ T S₁.x₀ = S₂.x₀ ∧
      (∀ x u, S₁.toSSR.h x u = S₂.toSSR.h (T x) u)

/-- Unfolded definition of `SAS.IsIsomorphic`. -/
theorem isIsomorphic_def (S₁ S₂ : SAS U n ny) :
    S₁.IsIsomorphic S₂ ↔ ∃ T : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ),
      (∀ x u, T (S₁.toSSR.f x u) = S₂.toSSR.f (T x) u) ∧ T S₁.x₀ = S₂.x₀ ∧
        (∀ x u, S₁.toSSR.h x u = S₂.toSSR.h (T x) u) := Iff.rfl

/-- Reflexivity of SAS isomorphism. -/
theorem isIsomorphic_refl (S : SAS U n ny) : S.IsIsomorphic S :=
  ⟨AffineEquiv.refl ℝ (Fin n → ℝ), fun _ _ ↦ rfl, rfl, fun _ _ ↦ rfl⟩

/-- Symmetry of SAS isomorphism. -/
theorem isIsomorphic_symm {S₁ S₂ : SAS U n ny} (h : S₁.IsIsomorphic S₂) : S₂.IsIsomorphic S₁ := by
  obtain ⟨T, hf, hx₀, hh⟩ := h
  refine ⟨T.symm, fun x u ↦ ?_, by rw [← hx₀, T.symm_apply_apply], fun x u ↦ ?_⟩
  · have hstep := hf (T.symm x) u; rw [T.apply_symm_apply] at hstep
    rw [← hstep, T.symm_apply_apply]
  · have hstep := hh (T.symm x) u; rw [T.apply_symm_apply] at hstep; exact hstep.symm

end SAS

/-- Zero-initial-state SAS `Σ_R` constructed from an SLS `R` and response map `H`. -/
def sasOfSLS {U : Type*} {n ny : ℕ} (H : List U → Fin ny → ℝ) (R : SLS U n ny U) :
    SAS U n ny where
  A := R.A; b := R.B; x₀ := 0; C := R.C; d := H []

@[simp, grind =] theorem sasOfSLS_A {U : Type*} {n ny : ℕ} (H : List U → Fin ny → ℝ)
    (R : SLS U n ny U) (u : U) : (sasOfSLS H R).A u = R.A u := by rfl
@[simp, grind =] theorem sasOfSLS_b {U : Type*} {n ny : ℕ} (H : List U → Fin ny → ℝ)
    (R : SLS U n ny U) (u : U) : (sasOfSLS H R).b u = R.B u := by rfl
@[simp, grind =] theorem sasOfSLS_x₀ {U : Type*} {n ny : ℕ} (H : List U → Fin ny → ℝ)
    (R : SLS U n ny U) : (sasOfSLS H R).x₀ = 0 := by rfl
@[simp, grind =] theorem sasOfSLS_C {U : Type*} {n ny : ℕ} (H : List U → Fin ny → ℝ)
    (R : SLS U n ny U) : (sasOfSLS H R).C = R.C := by rfl
@[simp, grind =] theorem sasOfSLS_d {U : Type*} {n ny : ℕ} (H : List U → Fin ny → ℝ)
    (R : SLS U n ny U) : (sasOfSLS H R).d = H [] := by rfl
@[simp, grind =] theorem assocSLS_sasOfSLS {U : Type*} {n ny : ℕ} (H : List U → Fin ny → ℝ)
    (R : SLS U n ny U) : (sasOfSLS H R).assocSLS = R := by ext <;> simp [SAS.assocSLS]

/-! ### 2. Realization, Minimality, and Isomorphism Equivalences -/

section SASRealization

variable {U : Type*} {n ny : ℕ}

/-- A SAS `S` realizes `H` iff `S.assocSLS` realizes `assocΨ H` and `C x₀ + d = H []`. -/
theorem SAS.realizes_iff_assocSLS (S : SAS U n ny) (H : List U → Fin ny → ℝ) :
    S.Realizes H ↔ S.assocSLS.Realizes (assocΨ H) ∧ S.C *ᵥ S.x₀ + S.d = H [] := by
  rw [SAS.realizes_def, SLS.realizes_def]
  constructor
  · intro h; refine ⟨fun u v ↦ ?_, (h []).symm⟩; rw [assocΨ_apply, h (u :: v), h v]
    have hsub : (S.C *ᵥ S.toSSR.state S.x₀ (u :: v) + S.d) -
        (S.C *ᵥ S.toSSR.state S.x₀ v + S.d) =
        S.C *ᵥ (S.toSSR.state S.x₀ (u :: v) - S.toSSR.state S.x₀ v) := by
      rw [Matrix.mulVec_sub]; abel
    rw [hsub, S.toSSR_state_cons_sub]; rfl
  · rintro ⟨hassoc, hnil⟩ w; induction w with
    | nil => rw [SSR.state_nil]; exact hnil.symm
    | cons u v ih =>
      have h1 : H (u :: v) = assocΨ H u v + H v := by rw [assocΨ_apply]; abel
      rw [h1, hassoc u v, ih]
      change S.C *ᵥ (wordProd S.A v *ᵥ (S.A u *ᵥ S.x₀ + S.b u - S.x₀)) +
          (S.C *ᵥ S.toSSR.state S.x₀ v + S.d) = S.C *ᵥ S.toSSR.state S.x₀ (u :: v) + S.d
      rw [← S.toSSR_state_cons_sub, ← add_assoc, ← Matrix.mulVec_add, sub_add_cancel]

/-- A SAS `S` is affine-reachable iff `S.assocSLS` is span-reachable. -/
theorem SAS.isAffineReachable_iff_assocSLS (S : SAS U n ny) :
    S.toSSR.IsAffineReachable ↔ S.assocSLS.toSSR.IsSpanReachable := by
  rw [SSR.isAffineReachable_def, SLS.isSpanReachable_iff]
  let P : Set (Fin n → ℝ) := {x | ∃ (_ : Unit) (w : List U), x = S.toSSR.state S.x₀ w}
  have hx0_mem : S.x₀ ∈ P := ⟨(), [], rfl⟩; change affineSpan ℝ P = ⊤ ↔ _
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
      (Fin n → ℝ) ⟨S.x₀, hx0_mem⟩, vectorSpan_eq_span_vsub_set_right ℝ hx0_mem]
  have hspan_eq : Submodule.span ℝ ((· -ᵥ S.x₀) '' P) = Submodule.span ℝ
      {x | ∃ (u : U) (w : List U), x = wordProd S.assocSLS.A w *ᵥ S.assocSLS.B u} := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro y ⟨x, ⟨_, w, rfl⟩, rfl⟩; change S.toSSR.state S.x₀ w - S.x₀ ∈ _
      induction w with
      | nil => simp
      | cons u v ih =>
        have hdecomp : S.toSSR.state S.x₀ (u :: v) - S.x₀ =
            (S.toSSR.state S.x₀ (u :: v) - S.toSSR.state S.x₀ v) +
            (S.toSSR.state S.x₀ v - S.x₀) := by abel
        rw [hdecomp, S.toSSR_state_cons_sub]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨u, v, rfl⟩) ih
    · rw [Submodule.span_le]; rintro y ⟨u, w, rfl⟩
      change wordProd S.A w *ᵥ (S.A u *ᵥ S.x₀ + S.b u - S.x₀) ∈ _; rw [← S.toSSR_state_cons_sub]
      have h1 : S.toSSR.state S.x₀ (u :: w) - S.x₀ ∈ Submodule.span ℝ ((· -ᵥ S.x₀) '' P) :=
        Submodule.subset_span ⟨S.toSSR.state S.x₀ (u :: w), ⟨(), u :: w, rfl⟩, rfl⟩
      have h2 : S.toSSR.state S.x₀ w - S.x₀ ∈ Submodule.span ℝ ((· -ᵥ S.x₀) '' P) :=
        Submodule.subset_span ⟨S.toSSR.state S.x₀ w, ⟨(), w, rfl⟩, rfl⟩
      have heq : S.toSSR.state S.x₀ (u :: w) - S.toSSR.state S.x₀ w =
          (S.toSSR.state S.x₀ (u :: w) - S.x₀) - (S.toSSR.state S.x₀ w - S.x₀) := by abel
      rw [heq]; exact Submodule.sub_mem _ h1 h2
  rw [hspan_eq]

/-- A SAS `S` is observable iff `S.assocSLS` is observable (for nonempty `U`). -/
theorem SAS.isObservable_iff_assocSLS [Nonempty U] (S : SAS U n ny) :
    S.toSSR.IsObservable ↔ S.assocSLS.toSSR.IsObservable := by
  rw [SSR.isObservable_def, SLS.isObservable_iff]; obtain ⟨u₀⟩ := ‹Nonempty U›; constructor
  · intro hobs x hx; by_contra hx0; obtain ⟨v, _, hne⟩ := hobs x 0 hx0; apply hne
    rw [SSR.output_def, SSR.output_def, SAS.toSSR_h, SAS.toSSR_h]
    have hs : (S.C *ᵥ S.toSSR.state x v + S.d) - (S.C *ᵥ S.toSSR.state 0 v + S.d) = 0 := by
      have h1 : (S.C *ᵥ S.toSSR.state x v + S.d) - (S.C *ᵥ S.toSSR.state 0 v + S.d) =
          S.C *ᵥ (S.toSSR.state x v - S.toSSR.state 0 v) := by rw [Matrix.mulVec_sub]; abel
      rw [h1, S.toSSR_state_sub, sub_zero]; exact hx v
    exact sub_eq_zero.mp hs
  · intro hker x₀ x₁ hne
    have hnot : ¬ ∀ w : List U, S.assocSLS.C *ᵥ (wordProd S.assocSLS.A w *ᵥ (x₀ - x₁)) = 0 :=
      fun h ↦ sub_ne_zero.mpr hne (hker (x₀ - x₁) h)
    push Not at hnot; obtain ⟨w, hw⟩ := hnot; refine ⟨w, u₀, fun heq ↦ hw ?_⟩
    rw [SSR.output_def, SSR.output_def, SAS.toSSR_h, SAS.toSSR_h] at heq
    have hs : S.C *ᵥ (S.toSSR.state x₀ w - S.toSSR.state x₁ w) = 0 := by
      rw [Matrix.mulVec_sub]
      have h1 : S.C *ᵥ S.toSSR.state x₀ w - S.C *ᵥ S.toSSR.state x₁ w =
          (S.C *ᵥ S.toSSR.state x₀ w + S.d) - (S.C *ᵥ S.toSSR.state x₁ w + S.d) := by abel
      rw [h1, heq, sub_self]
    rwa [S.toSSR_state_sub] at hs

/-- An affine isomorphism of SASs induces a linear isomorphism of their associated SLSs. -/
theorem SAS.isIsomorphic_implies_assocSLS [Nonempty U] {S₁ S₂ : SAS U n ny}
    (h : S₁.IsIsomorphic S₂) : S₁.assocSLS.IsIsomorphic S₂.assocSLS := by
  obtain ⟨T, hf, hx₀, hh⟩ := h
  have hT_add : ∀ x : Fin n → ℝ, T x = T.linear x + T 0 := fun x ↦ by
    simpa [vadd_eq_add] using T.map_vadd 0 x
  have hsub_add : ∀ a b c : Fin n → ℝ, (a + c) - (b + c) = a - b := fun _ _ _ ↦ by abel
  rw [SLS.isIsomorphic_iff_linearEquiv]; refine ⟨T.linear, fun x u ↦ ?_, fun u ↦ ?_, fun x u ↦ ?_⟩
  · have h1 := congrArg₂ (· - ·) (hT_add (S₁.toSSR.f x u)) (hT_add (S₁.toSSR.f 0 u))
    have harg : S₁.toSSR.f x u - S₁.toSSR.f 0 u = S₁.A u *ᵥ x := by
      change (S₁.A u *ᵥ x + S₁.b u) - (S₁.A u *ᵥ 0 + S₁.b u) = S₁.A u *ᵥ x; simp
    rw [hsub_add, ← map_sub T.linear, harg, hf x u, hf 0 u] at h1
    change T.linear (S₁.A u *ᵥ x) = S₂.A u *ᵥ T.linear x
    have hsub2 : T x - T 0 = T.linear x := by rw [hT_add x]; abel
    rw [← h1]
    change (S₂.A u *ᵥ T x + S₂.b u) - (S₂.A u *ᵥ T 0 + S₂.b u) = S₂.A u *ᵥ T.linear x
    rw [hsub_add, ← Matrix.mulVec_sub, hsub2]
  · have h1 := congrArg₂ (· - ·) (hT_add (S₁.toSSR.f S₁.x₀ u)) (hT_add S₁.x₀)
    have harg : S₁.toSSR.f S₁.x₀ u - S₁.x₀ = S₁.A u *ᵥ S₁.x₀ + S₁.b u - S₁.x₀ := rfl
    rw [hsub_add, ← map_sub T.linear, harg, hf S₁.x₀ u, hx₀] at h1; exact h1.symm
  · have hsub1 : S₁.C *ᵥ x = S₁.toSSR.h x u - S₁.toSSR.h 0 u := by
      change S₁.C *ᵥ x = (S₁.C *ᵥ x + S₁.d) - (S₁.C *ᵥ 0 + S₁.d); simp
    have hsub2 : T x - T 0 = T.linear x := by rw [hT_add x]; abel
    change S₁.C *ᵥ x = S₂.C *ᵥ T.linear x; rw [hsub1, hh x u, hh 0 u]
    change (S₂.C *ᵥ T x + S₂.d) - (S₂.C *ᵥ T 0 + S₂.d) = S₂.C *ᵥ T.linear x
    have hsub_d : ∀ a b c : Fin ny → ℝ, (a + c) - (b + c) = a - b := fun _ _ _ ↦ by abel
    rw [hsub_d, ← Matrix.mulVec_sub, hsub2]

/-- An SLS isomorphism between `S₁.assocSLS` and `S₂.assocSLS` lifts to an affine SAS
isomorphism `S₁.IsIsomorphic S₂` whenever `S₁.C x₁₀ + S₁.d = S₂.C x₂₀ + S₂.d`. -/
theorem SAS.isIsomorphic_of_assocSLS [Nonempty U] {S₁ S₂ : SAS U n ny}
    (hd : S₁.C *ᵥ S₁.x₀ + S₁.d = S₂.C *ᵥ S₂.x₀ + S₂.d)
    (h : S₁.assocSLS.IsIsomorphic S₂.assocSLS) : S₁.IsIsomorphic S₂ := by
  rw [SLS.isIsomorphic_iff_linearEquiv] at h; obtain ⟨L, hA, hB, hC⟩ := h
  refine ⟨AffineEquiv.ofLinearEquiv L S₁.x₀ S₂.x₀, fun x u ↦ ?_, by simp, fun x u ↦ ?_⟩
  · change L ((S₁.A u *ᵥ x + S₁.b u) - S₁.x₀) + S₂.x₀ =
      S₂.A u *ᵥ (L (x - S₁.x₀) + S₂.x₀) + S₂.b u
    have hsplit : (S₁.A u *ᵥ x + S₁.b u) - S₁.x₀ =
        S₁.A u *ᵥ (x - S₁.x₀) + (S₁.A u *ᵥ S₁.x₀ + S₁.b u - S₁.x₀) := by
      rw [Matrix.mulVec_sub]; abel
    have h1 : L (S₁.A u *ᵥ (x - S₁.x₀)) = S₂.A u *ᵥ L (x - S₁.x₀) := hA (x - S₁.x₀) u
    have h2 : L (S₁.A u *ᵥ S₁.x₀ + S₁.b u - S₁.x₀) = S₂.A u *ᵥ S₂.x₀ + S₂.b u - S₂.x₀ := hB u
    rw [hsplit, map_add, h1, h2, Matrix.mulVec_add]; abel
  · change S₁.C *ᵥ x + S₁.d = S₂.C *ᵥ (L (x - S₁.x₀) + S₂.x₀) + S₂.d
    have h1 : S₂.C *ᵥ L (x - S₁.x₀) = S₁.C *ᵥ (x - S₁.x₀) := (hC (x - S₁.x₀) u).symm
    rw [Matrix.mulVec_add, h1, Matrix.mulVec_sub]
    have hadd : S₁.C *ᵥ x - S₁.C *ᵥ S₁.x₀ + S₂.C *ᵥ S₂.x₀ + S₂.d =
        S₁.C *ᵥ x - (S₁.C *ᵥ S₁.x₀ + S₁.d) + (S₂.C *ᵥ S₂.x₀ + S₂.d) + S₁.d := by abel
    rw [hadd, hd]; abel

/-- `sasOfSLS H R` realizes `H` iff `R` realizes `assocΨ H`. -/
theorem sasOfSLS_realizes (H : List U → Fin ny → ℝ) (R : SLS U n ny U) :
    (sasOfSLS H R).Realizes H ↔ R.Realizes (assocΨ H) := by
  rw [SAS.realizes_iff_assocSLS, assocSLS_sasOfSLS]; simp

/-- For `sasOfSLS H R`, affine-reachability is equivalent to span-reachability of `R`. -/
theorem sasOfSLS_isAffineReachable_iff (H : List U → Fin ny → ℝ) (R : SLS U n ny U) :
    (sasOfSLS H R).toSSR.IsAffineReachable ↔ R.toSSR.IsSpanReachable := by
  rw [SAS.isAffineReachable_iff_assocSLS, assocSLS_sasOfSLS]

/-- For `sasOfSLS H R`, span-reachability and affine-reachability are equivalent (`x₀ = 0`). -/
theorem sasOfSLS_isSpanReachable_iff_isAffineReachable (H : List U → Fin ny → ℝ)
    (R : SLS U n ny U) :
    (sasOfSLS H R).toSSR.IsSpanReachable ↔ (sasOfSLS H R).toSSR.IsAffineReachable := by
  rw [SSR.isSpanReachable_def, SSR.isAffineReachable_def]
  let P : Set (Fin n → ℝ) := {x | ∃ (_ : Unit) (w : List U), x = (sasOfSLS H R).toSSR.state 0 w}
  have h0 : (0 : Fin n → ℝ) ∈ P := ⟨(), [], rfl⟩; change Submodule.span ℝ P = ⊤ ↔ affineSpan ℝ P = ⊤
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ (Fin n → ℝ)
      (Fin n → ℝ) ⟨0, h0⟩, vectorSpan_eq_span_vsub_set_right ℝ h0]
  have himg : (· -ᵥ (0 : Fin n → ℝ)) '' P = P := by ext x; simp
  rw [himg]

/-- `sasOfSLS H R` is span-reachable iff `R` is span-reachable. -/
theorem sasOfSLS_isSpanReachable_iff (H : List U → Fin ny → ℝ) (R : SLS U n ny U) :
    (sasOfSLS H R).toSSR.IsSpanReachable ↔ R.toSSR.IsSpanReachable :=
  (sasOfSLS_isSpanReachable_iff_isAffineReachable H R).trans (sasOfSLS_isAffineReachable_iff H R)

/-- `sasOfSLS H R` is observable iff `R` is observable (for nonempty `U`). -/
theorem sasOfSLS_isObservable_iff [Nonempty U] (H : List U → Fin ny → ℝ) (R : SLS U n ny U) :
    (sasOfSLS H R).toSSR.IsObservable ↔ R.toSSR.IsObservable := by
  rw [SAS.isObservable_iff_assocSLS, assocSLS_sasOfSLS]

/-- `sasOfSLS H R₁` and `sasOfSLS H R₂` are SAS-isomorphic iff `R₁` and `R₂` are
SLS-isomorphic (for nonempty `U`). -/
theorem sasOfSLS_isIsomorphic_iff [Nonempty U] (H : List U → Fin ny → ℝ) (R₁ R₂ : SLS U n ny U) :
    (sasOfSLS H R₁).IsIsomorphic (sasOfSLS H R₂) ↔ R₁.IsIsomorphic R₂ :=
  ⟨fun h ↦ by simpa [assocSLS_sasOfSLS] using SAS.isIsomorphic_implies_assocSLS h,
   fun h ↦ SAS.isIsomorphic_of_assocSLS (by simp) (by simpa [assocSLS_sasOfSLS] using h)⟩

/-- If `S` is a minimal SAS realization of `H`, then `S.assocSLS` is a minimal SLS realization of
`assocΨ H`. -/
theorem SAS.IsMinimal.assocSLS {S : SAS U n ny} {H : List U → Fin ny → ℝ}
    (hmin : S.IsMinimal H) : S.assocSLS.IsMinimal (assocΨ H) :=
  ⟨((S.realizes_iff_assocSLS H).mp hmin.1).1,
   fun R' hR' ↦ hmin.2 (sasOfSLS H R') ((sasOfSLS_realizes H R').mpr hR')⟩

/-- `sasOfSLS H R` is a minimal SAS realization of `H` iff `R` is minimal for `assocΨ H`. -/
theorem sasOfSLS_isMinimal_iff (H : List U → Fin ny → ℝ) (R : SLS U n ny U) :
    (sasOfSLS H R).IsMinimal H ↔ R.IsMinimal (assocΨ H) :=
  ⟨fun hmin ↦ by simpa [assocSLS_sasOfSLS] using hmin.assocSLS,
   fun hmin ↦ ⟨(sasOfSLS_realizes H R).mpr hmin.1,
     fun S' hS' ↦ hmin.2 S'.assocSLS ((S'.realizes_iff_assocSLS H).mp hS').1⟩⟩

/-- `H` admits a finite-dimensional SAS realization iff `hankelSpace (assocΨ H)` is
finite-dimensional over `ℝ`. -/
theorem realizes_sas_iff_finite_hankelSpace (H : List U → Fin ny → ℝ) :
    (∃ (n : ℕ) (S : SAS U n ny), S.Realizes H) ↔ Module.Finite ℝ (hankelSpace (assocΨ H)) :=
  ⟨fun ⟨n, S, hreal⟩ ↦ (realizes_sls_iff_finite_hankelSpace (assocΨ H)).mp
     ⟨n, S.assocSLS, ((S.realizes_iff_assocSLS H).mp hreal).1⟩,
   fun hfin ↦ let ⟨n, R, hR⟩ := (realizes_sls_iff_finite_hankelSpace (assocΨ H)).mpr hfin
     ⟨n, sasOfSLS H R, (sasOfSLS_realizes H R).mpr hR⟩⟩

/-- Every minimal SAS realization of `H` has state dimension equal to `hankelRank (assocΨ H)`. -/
theorem minimal_sas_dim_eq_hankelRank {S : SAS U n ny} {H : List U → Fin ny → ℝ}
    (hmin : S.IsMinimal H) : n = hankelRank (assocΨ H) :=
  minimal_sls_dim_eq_hankelRank S.assocSLS (assocΨ H) hmin.assocSLS

/-- A SAS realization `S` of `H` is minimal iff `S` is affine-reachable and observable
(for nonempty `U`). -/
theorem isMinimal_sas_iff [Nonempty U] (S : SAS U n ny) (H : List U → Fin ny → ℝ)
    (hreal : S.Realizes H) : S.IsMinimal H ↔ S.toSSR.IsAffineReachable ∧ S.toSSR.IsObservable := by
  have h1 : S.IsMinimal H ↔ S.assocSLS.IsMinimal (assocΨ H) := ⟨fun h ↦ h.assocSLS,
    fun hmin ↦ ⟨hreal, fun S' hS' ↦ hmin.2 S'.assocSLS ((S'.realizes_iff_assocSLS H).mp hS').1⟩⟩
  rw [h1, isMinimal_sls_iff S.assocSLS (assocΨ H) ((S.realizes_iff_assocSLS H).mp hreal).1,
    S.isAffineReachable_iff_assocSLS, S.isObservable_iff_assocSLS]

/-- Any two minimal SAS realizations of `H` have the same state dimension and are isomorphic
as SASs (for nonempty `U`). -/
theorem minimal_sas_isomorphic [Nonempty U] {n₁ n₂ : ℕ} (S₁ : SAS U n₁ ny) (S₂ : SAS U n₂ ny)
    (H : List U → Fin ny → ℝ) (h₁ : S₁.IsMinimal H) (h₂ : S₂.IsMinimal H) :
    ∃ hdim : n₁ = n₂, S₁.IsIsomorphic (hdim ▸ S₂) := by
  obtain ⟨hdim, hiso⟩ :=
    minimal_sls_isomorphic S₁.assocSLS S₂.assocSLS (assocΨ H) h₁.assocSLS h₂.assocSLS
  subst hdim; exact ⟨rfl, SAS.isIsomorphic_of_assocSLS
    (((S₁.realizes_iff_assocSLS H).mp h₁.1).2.trans
      ((S₂.realizes_iff_assocSLS H).mp h₂.1).2.symm) hiso⟩

end SASRealization

end

end Papers.arxiv_2607_03849
