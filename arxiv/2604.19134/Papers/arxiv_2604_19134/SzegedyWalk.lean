module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Kubota, Kiyoto Yoshino, "Arc search in
   graphs via Szegedy walks", arXiv:2604.19134 (v1), https://arxiv.org/abs/2604.19134v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.FiniteSimpleGroup.ArcTransitiveGraph.Basic
public import Papers.arxiv_2604_19134.GroverWalk

/-!
# Edge-Signed Szegedy Walks and Symmetry of Quantum Arc Search

Formalizes Section 3 ("Quantum search and symmetry of graphs") of Sho Kubota and Kiyoto Yoshino,
*Arc search in graphs via Szegedy walks* (`arXiv:2604.19134v1`,
`main_02.tex`).

## Main declarations

- **Arc sign functions & oracle matrices**: `IsArcSign`, `IsMarkedArc`, `arcOracleMatrix`
  ($\mathcal{O}_\sigma$), `singleArcSign` ($\sigma_z$), `isArcSign_singleArcSign`,
  `arcInitialState` ($\mathbf{j}$).
- **Signed boundary & edge-signed Szegedy walk**: `signedBoundary` ($d_\sigma$),
  `signedBoundary_eq_groverBoundary_mul_arcOracleMatrix` (Lemma 3.1),
  `szegedyWalk` ($U_\sigma = S(2 d_\sigma^* d_\sigma - I)$), `szegedyWalk_conjTranspose_mul_self`,
  `szegedyWalk_mul_conjTranspose_self`, `szegedyWalk_pow_conjTranspose_mul_self`,
  `szegedyWalk_apply` (Eq. (3.1), `main_02.tex:423–425`), `arcObsProb`, `arcSuccessProb`,
  `arcSuccessProb_singleArcSign`.
- **Symmetry and arc-transitivity theorems**:
  - Lemma 3.2: `arcPermMatrix_conjTranspose_mul_arcOracleMatrix_singleArcSign`.
  - Theorem 3.3: `arcPermMatrix_conjTranspose_mul_szegedyWalk_singleArcSign`.
  - Corollary 3.4: `szegedyWalk_singleArcSign_pow_mulVec_arcInitialState_eq`,
    `norm_sq_szegedyWalk_singleArcSign_pow_mulVec_arcInitialState_eq`.
  - Corollary 3.5: `IsArcTransitive`, `sArcOneEquivDart`,
    `sArcOneEquivDart_iso_smul`, `IsSArcTransitive.isArcTransitive`,
    `isArcTransitive_iff_isSArcTransitive_of_forall_exists_adj`,
    `norm_sq_szegedyWalk_singleArcSign_eq_of_mem_orbit`,
    `norm_sq_szegedyWalk_singleArcSign_eq_of_orbit_eq`,
    `IsArcTransitive.norm_sq_szegedyWalk_singleArcSign_eq`.

## Source correspondence

- Section 3 (`main_02.tex:406–578`): Eq. (3.1) (`main_02.tex:423`), Lemmas 3.1–3.2, Theorem 3.3,
  and Corollaries 3.4–3.5 (`main_02.tex:447–575`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_19134

open Finset Matrix SimpleGraph

private lemma dartEquiv_symm' {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (g : G ≃g G') : g.dartEquiv.symm = g.symm.dartEquiv :=
  Equiv.ext fun _ ↦ rfl

/-! ### 1. Arc Sign Functions, Oracle Matrices, and Initial State -/

section SignFunctions

variable {V : Type*} (G : SimpleGraph V)

/-- A mapping `σ : G.Dart → ℝ` is an arc sign function if `σ(a) ∈ {1, -1}` for all `a : G.Dart`
and `σ(a) = -1` implies `σ(a.symm) = 1` (at most one direction of each edge carries `-1`). -/
@[nolint defsWithUnderscore]
def IsArcSign (σ : G.Dart → ℝ) : Prop :=
  (∀ a : G.Dart, σ a = 1 ∨ σ a = -1) ∧ ∀ a : G.Dart, σ a = -1 → σ a.symm = 1

@[simp, grind =]
theorem isArcSign_iff (σ : G.Dart → ℝ) :
    IsArcSign G σ ↔
      (∀ a : G.Dart, σ a = 1 ∨ σ a = -1) ∧ ∀ a : G.Dart, σ a = -1 → σ a.symm = 1 := Iff.rfl

variable {G}

/-- Every value of an arc sign function satisfies `σ a * σ a = 1`. -/
theorem IsArcSign.mul_self_eq_one {σ : G.Dart → ℝ} (hσ : IsArcSign G σ) (a : G.Dart) :
    σ a * σ a = 1 := by rcases hσ.1 a with ha | ha <;> simp [ha]

/-- Every value of an arc sign function satisfies `σ a ^ 2 = 1`. -/
theorem IsArcSign.sq_eq_one {σ : G.Dart → ℝ} (hσ : IsArcSign G σ) (a : G.Dart) :
    σ a ^ 2 = 1 := by rw [sq, hσ.mul_self_eq_one a]

variable (G)

/-- An arc `a : G.Dart` is a marked arc for `σ` if `σ a = -1`. -/
@[nolint defsWithUnderscore]
def IsMarkedArc (σ : G.Dart → ℝ) (a : G.Dart) : Prop := σ a = -1

@[simp, grind =]
theorem isMarkedArc_iff (σ : G.Dart → ℝ) (a : G.Dart) :
    IsMarkedArc G σ a ↔ σ a = -1 := Iff.rfl

end SignFunctions

section ArcOracleAndSingleSign

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The diagonal arc oracle matrix `\mathcal{O}_σ ∈ ℂ^{G.Dart × G.Dart}` defined by
`(\mathcal{O}_σ)_{a, b} = σ(a) δ_{a, b}`. -/
@[nolint defsWithUnderscore]
def arcOracleMatrix (σ : G.Dart → ℝ) : Matrix G.Dart G.Dart ℂ :=
  Matrix.of fun a b ↦ if a = b then (σ a : ℂ) else 0

/-- Definitional expansion of `arcOracleMatrix`. -/
theorem arcOracleMatrix_def (σ : G.Dart → ℝ) :
    arcOracleMatrix G σ = Matrix.of fun a b ↦ if a = b then (σ a : ℂ) else 0 := by rfl

@[simp, grind =]
theorem arcOracleMatrix_apply (σ : G.Dart → ℝ) (a b : G.Dart) :
    arcOracleMatrix G σ a b = if a = b then (σ a : ℂ) else 0 := by rfl

@[simp]
theorem arcOracleMatrix_conjTranspose (σ : G.Dart → ℝ) :
    (arcOracleMatrix G σ)ᴴ = arcOracleMatrix G σ := by
  ext a b; rw [Matrix.conjTranspose_apply, arcOracleMatrix_apply, arcOracleMatrix_apply]
  by_cases hab : b = a
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- The single-arc sign function `σ_z : G.Dart → ℝ` assigning `-1` to `z` and `1` to all other
arcs `w ≠ z`. -/
@[nolint defsWithUnderscore]
def singleArcSign (z : G.Dart) (w : G.Dart) : ℝ := if w = z then -1 else 1

/-- Definitional expansion of `singleArcSign`. -/
theorem singleArcSign_def (z : G.Dart) :
    singleArcSign G z = fun w ↦ if w = z then -1 else 1 := by rfl

@[grind =]
theorem singleArcSign_apply (z w : G.Dart) :
    singleArcSign G z w = if w = z then -1 else 1 := by rfl

@[simp, grind =]
theorem singleArcSign_self (z : G.Dart) : singleArcSign G z z = -1 := by simp [singleArcSign]

/-- On any arc `w ≠ z`, `singleArcSign G z w = 1`. -/
theorem singleArcSign_of_ne {z w : G.Dart} (h : w ≠ z) :
    singleArcSign G z w = 1 := by simp [singleArcSign, h]

@[simp, grind =]
theorem singleArcSign_symm (z : G.Dart) : singleArcSign G z z.symm = 1 :=
  singleArcSign_of_ne G (Dart.symm_ne z)

/-- The single-arc sign function `singleArcSign G z` satisfies `IsArcSign G`. -/
theorem isArcSign_singleArcSign (z : G.Dart) : IsArcSign G (singleArcSign G z) := by
  refine ⟨fun a ↦ ?_, fun a ha ↦ ?_⟩
  · by_cases h : a = z
    · right; simp [singleArcSign, h]
    · left; simp [singleArcSign, h]
  · have haz : a = z := by by_contra hne; linarith [singleArcSign_of_ne G hne]
    subst haz; exact singleArcSign_symm G a

@[simp, grind =]
theorem singleArcSign_mul_self (z w : G.Dart) :
    singleArcSign G z w * singleArcSign G z w = 1 :=
  (isArcSign_singleArcSign G z).mul_self_eq_one w

end ArcOracleAndSingleSign

section ArcInitialStateDef

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The uniform initial arc state `\mathbf{j} = (1 / √|G.Dart|) [1, …, 1]^T`. -/
@[nolint defsWithUnderscore]
noncomputable def arcInitialState : G.Dart → ℂ :=
  fun _ ↦ (1 : ℂ) / ((Real.sqrt (Fintype.card G.Dart) : ℝ) : ℂ)

/-- Definitional expansion of `arcInitialState`. -/
theorem arcInitialState_def :
    arcInitialState G = fun _ ↦ (1 : ℂ) / ((Real.sqrt (Fintype.card G.Dart) : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem arcInitialState_apply (a : G.Dart) :
    arcInitialState G a = (1 : ℂ) / ((Real.sqrt (Fintype.card G.Dart) : ℝ) : ℂ) := by rfl

end ArcInitialStateDef

/-! ### 2. Signed Boundary Matrix, Edge-Signed Szegedy Walk, and Lemmas 3.1–3.2 & Theorem 3.3 -/

section SzegedyWalkSearch

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The signed boundary matrix `d_σ ∈ ℂ^{V × G.Dart}` with entry
`(d_σ)_{x, a} = (σ(a) / √(deg x)) δ_{x, a.snd}`. -/
@[nolint defsWithUnderscore]
noncomputable def signedBoundary (σ : G.Dart → ℝ) : Matrix V G.Dart ℂ :=
  Matrix.of fun x a ↦ if x = a.snd then (σ a : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ) else 0

/-- Definitional expansion of `signedBoundary`. -/
theorem signedBoundary_def (σ : G.Dart → ℝ) :
    signedBoundary G σ =
      Matrix.of fun x a ↦ if x = a.snd then (σ a : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ) else 0 :=
  by rfl

@[simp, grind =]
theorem signedBoundary_apply (σ : G.Dart → ℝ) (x : V) (a : G.Dart) :
    signedBoundary G σ x a =
      if x = a.snd then (σ a : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ) else 0 := by rfl

/-- Entry of the conjugate transpose `d_σ^*` of the signed boundary matrix. -/
@[grind =]
theorem signedBoundary_conjTranspose_apply (σ : G.Dart → ℝ) (a : G.Dart) (x : V) :
    (signedBoundary G σ)ᴴ a x =
      if x = a.snd then (σ a : ℂ) / ((Real.sqrt (G.degree x) : ℝ) : ℂ) else 0 := by
  rw [Matrix.conjTranspose_apply, signedBoundary_apply]; split_ifs <;> simp

@[simp, grind =]
theorem signedBoundary_conjTranspose_mulVec_apply (σ : G.Dart → ℝ) (f : V → ℂ) (z : G.Dart) :
    ((signedBoundary G σ)ᴴ *ᵥ f) z =
      ((σ z : ℂ) / ((Real.sqrt (G.degree z.snd) : ℝ) : ℂ)) * f z.snd := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single z.snd (fun x _ hx ↦ by simp [hx])
    (fun h ↦ absurd (Finset.mem_univ z.snd) h)]; simp

@[simp, grind =]
theorem groverShift_mul_signedBoundary_conjTranspose_mulVec_apply
    (σ : G.Dart → ℝ) (f : V → ℂ) (z : G.Dart) :
    ((groverShift G * (signedBoundary G σ)ᴴ) *ᵥ f) z =
      ((σ z.symm : ℂ) / ((Real.sqrt (G.degree z.fst) : ℝ) : ℂ)) * f z.fst := by
  rw [← Matrix.mulVec_mulVec, groverShift_mulVec_apply,
    signedBoundary_conjTranspose_mulVec_apply, dart_snd_symm]

/-- Factorization `d_σ = d \mathcal{O}_σ` of the signed boundary matrix into the Grover boundary
matrix and the diagonal arc oracle matrix. -/
theorem signedBoundary_eq_groverBoundary_mul_arcOracleMatrix (σ : G.Dart → ℝ) :
    signedBoundary G σ = groverBoundary G * arcOracleMatrix G σ := by
  ext x a; rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single a (fun z _ hz ↦ by simp [hz]) (fun h ↦ absurd (Finset.mem_univ a) h)]
  by_cases h : x = a.snd <;> simp [h, div_eq_inv_mul]

private lemma arcOracleMatrix_mul_self_of_mul_self_eq_one {σ : G.Dart → ℝ}
    (hσ : ∀ a, σ a * σ a = 1) :
    arcOracleMatrix G σ * arcOracleMatrix G σ = 1 := by
  ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a (fun c _ hc ↦ by simp [Ne.symm hc])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  by_cases hab : a = b
  · subst hab
    have h1 : (σ a : ℂ) * (σ a : ℂ) = 1 := by exact_mod_cast hσ a
    simp [h1]
  · simp [hab]

private lemma signedBoundary_mul_conjTranspose_eq_groverBoundary {σ : G.Dart → ℝ}
    (hσ : ∀ a, σ a * σ a = 1) :
    signedBoundary G σ * (signedBoundary G σ)ᴴ = groverBoundary G * (groverBoundary G)ᴴ := by
  calc signedBoundary G σ * (signedBoundary G σ)ᴴ
      = (groverBoundary G * arcOracleMatrix G σ) *
          (groverBoundary G * arcOracleMatrix G σ)ᴴ := by
          rw [signedBoundary_eq_groverBoundary_mul_arcOracleMatrix]
    _ = groverBoundary G * (arcOracleMatrix G σ * arcOracleMatrix G σ) *
          (groverBoundary G)ᴴ := by
          simp only [Matrix.conjTranspose_mul, arcOracleMatrix_conjTranspose, Matrix.mul_assoc]
    _ = groverBoundary G * (groverBoundary G)ᴴ := by
          rw [arcOracleMatrix_mul_self_of_mul_self_eq_one G hσ, Matrix.mul_one]

/-- Entrywise formula for `d_σ d_σ^*` when `σ(a)^2 = 1` for all `a`. -/
theorem signedBoundary_mul_conjTranspose_apply {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1)
    (x y : V) :
    (signedBoundary G σ * (signedBoundary G σ)ᴴ) x y =
      if x = y ∧ 0 < G.degree x then 1 else 0 := by
  rw [signedBoundary_mul_conjTranspose_eq_groverBoundary G hσ,
    groverBoundary_mul_conjTranspose_apply]

/-- On a graph without isolated vertices, `d_σ d_σ^* = I` whenever `σ(a)^2 = 1`. -/
theorem signedBoundary_mul_conjTranspose {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1)
    (hdeg : ∀ x : V, 0 < G.degree x) :
    signedBoundary G σ * (signedBoundary G σ)ᴴ = 1 := by
  rw [signedBoundary_mul_conjTranspose_eq_groverBoundary G hσ,
    groverBoundary_mul_conjTranspose G hdeg]

/-- Unconditional partial-isometry identity `d_σ d_σ^* d_σ = d_σ` whenever `σ(a)^2 = 1`. -/
theorem signedBoundary_mul_conjTranspose_mul_self {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1) :
    signedBoundary G σ * (signedBoundary G σ)ᴴ * signedBoundary G σ = signedBoundary G σ := by
  calc signedBoundary G σ * (signedBoundary G σ)ᴴ * signedBoundary G σ
      = (groverBoundary G * (groverBoundary G)ᴴ * groverBoundary G) *
          arcOracleMatrix G σ := by
          rw [signedBoundary_mul_conjTranspose_eq_groverBoundary G hσ,
            signedBoundary_eq_groverBoundary_mul_arcOracleMatrix, ← Matrix.mul_assoc]
    _ = signedBoundary G σ := by
          rw [groverBoundary_mul_conjTranspose_mul_self,
            ← signedBoundary_eq_groverBoundary_mul_arcOracleMatrix]

/-- The Szegedy walk time evolution matrix `U_σ = S (2 d_σ^* d_σ - I)`. -/
@[nolint defsWithUnderscore]
noncomputable def szegedyWalk (σ : G.Dart → ℝ) : Matrix G.Dart G.Dart ℂ :=
  groverShift G * ((2 : ℂ) • ((signedBoundary G σ)ᴴ * signedBoundary G σ) - 1)

/-- Definitional expansion of `szegedyWalk`. -/
theorem szegedyWalk_def (σ : G.Dart → ℝ) :
    szegedyWalk G σ =
      groverShift G * ((2 : ℂ) • ((signedBoundary G σ)ᴴ * signedBoundary G σ) - 1) := by rfl

private lemma signedCoin_mul_self {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1) :
    let C : Matrix G.Dart G.Dart ℂ :=
      (2 : ℂ) • ((signedBoundary G σ)ᴴ * signedBoundary G σ) - 1
    C * C = 1 := by
  intro C
  set P : Matrix G.Dart G.Dart ℂ := (signedBoundary G σ)ᴴ * signedBoundary G σ
  have hP2 : P * P = P := by
    calc P * P
        = (signedBoundary G σ)ᴴ *
            (signedBoundary G σ * (signedBoundary G σ)ᴴ * signedBoundary G σ) := by
            simp only [P, Matrix.mul_assoc]
      _ = P := by rw [signedBoundary_mul_conjTranspose_mul_self G hσ]
  rw [show C = (2 : ℂ) • P - 1 from rfl, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hP2]
  ext a b; simp; ring

/-- Unitarity relation `U_σ^* U_σ = I` whenever `σ(a)^2 = 1`. -/
theorem szegedyWalk_conjTranspose_mul_self {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1) :
    (szegedyWalk G σ)ᴴ * szegedyWalk G σ = 1 := by
  let C : Matrix G.Dart G.Dart ℂ :=
    (2 : ℂ) • ((signedBoundary G σ)ᴴ * signedBoundary G σ) - 1
  have hC_herm : Cᴴ = C := by
    simp [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  calc (szegedyWalk G σ)ᴴ * szegedyWalk G σ
      = (Cᴴ * (groverShift G)ᴴ) * (groverShift G * C) := by
          simp only [szegedyWalk_def, C, Matrix.conjTranspose_mul]
    _ = C * (groverShift G * groverShift G) * C := by
          rw [hC_herm, groverShift_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [groverShift_mul_self, Matrix.mul_one, signedCoin_mul_self G hσ]

/-- Unitarity relation `U_σ U_σ^* = I` whenever `σ(a)^2 = 1`. -/
theorem szegedyWalk_mul_conjTranspose_self {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1) :
    szegedyWalk G σ * (szegedyWalk G σ)ᴴ = 1 := by
  let C : Matrix G.Dart G.Dart ℂ :=
    (2 : ℂ) • ((signedBoundary G σ)ᴴ * signedBoundary G σ) - 1
  have hC_herm : Cᴴ = C := by
    simp [C, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]
  calc szegedyWalk G σ * (szegedyWalk G σ)ᴴ
      = (groverShift G * C) * (Cᴴ * (groverShift G)ᴴ) := by
          simp only [szegedyWalk_def, C, Matrix.conjTranspose_mul]
    _ = groverShift G * (C * C) * groverShift G := by
          rw [hC_herm, groverShift_conjTranspose]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [signedCoin_mul_self G hσ, Matrix.mul_one, groverShift_mul_self]

/-- Unitarity of powers `(U_σ^τ)^* U_σ^τ = I` for all `τ : ℕ` whenever `σ(a)^2 = 1`. -/
theorem szegedyWalk_pow_conjTranspose_mul_self {σ : G.Dart → ℝ} (hσ : ∀ a, σ a * σ a = 1)
    (τ : ℕ) :
    (szegedyWalk G σ ^ τ)ᴴ * (szegedyWalk G σ ^ τ) = 1 := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    calc (szegedyWalk G σ ^ (τ + 1))ᴴ * (szegedyWalk G σ ^ (τ + 1))
        = (szegedyWalk G σ)ᴴ * ((szegedyWalk G σ ^ τ)ᴴ * (szegedyWalk G σ ^ τ)) *
            szegedyWalk G σ := by simp only [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [ih, Matrix.mul_one, szegedyWalk_conjTranspose_mul_self G hσ]

/-- Entrywise formula for the Szegedy walk matrix `U_σ`:
`(U_σ)_{a, b} = (2 σ(a^{-1}) σ(b) / deg t(b)) δ_{o(a), t(b)} - δ_{a, b^{-1}}`. -/
theorem szegedyWalk_apply (σ : G.Dart → ℝ) (a b : G.Dart) :
    szegedyWalk G σ a b =
      (if a.fst = b.snd then (2 * σ a.symm * σ b : ℂ) / (G.degree b.snd : ℂ) else 0) -
        if a = b.symm then 1 else 0 := by
  rw [szegedyWalk_def, Matrix.mul_apply]
  rw [Finset.sum_eq_single a.symm (fun c _ hc ↦ by
    have hne : a ≠ c.symm := fun h ↦ hc (by simp [h])
    simp [hne]) (fun h ↦ absurd (Finset.mem_univ a.symm) h)]
  simp only [groverShift_apply, Dart.symm_symm, ↓reduceIte, one_mul, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  have h1 : (if a.symm = b then (1 : ℂ) else 0) = if a = b.symm then 1 else 0 := by
    have hiff : a.symm = b ↔ a = b.symm := ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
    simp [hiff]
  rw [h1]
  refine congrArg (· - if a = b.symm then (1 : ℂ) else 0) ?_
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single b.snd (fun x _ hx ↦ by simp [hx])
    (fun h ↦ absurd (Finset.mem_univ b.snd) h)]
  rw [signedBoundary_conjTranspose_apply, signedBoundary_apply, dart_snd_symm]
  simp only [↓reduceIte]
  by_cases hfst : a.fst = b.snd
  · rw [hfst]; simp only [↓reduceIte]
    have hsq : ((Real.sqrt (G.degree b.snd) : ℝ) : ℂ) * ((Real.sqrt (G.degree b.snd) : ℝ) : ℂ) =
        (G.degree b.snd : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (G.degree b.snd))
    rw [div_mul_div_comm, hsq]; ring
  · have hfst' : b.snd ≠ a.fst := Ne.symm hfst
    simp only [hfst', hfst, ↓reduceIte]; ring

/-- Expansion of the matrix-vector product `(U_σ *ᵥ v)_a = ∑ b, (U_σ)_{a, b} v_b`. -/
theorem szegedyWalk_mulVec_apply (σ : G.Dart → ℝ) (v : G.Dart → ℂ) (a : G.Dart) :
    (szegedyWalk G σ *ᵥ v) a = ∑ b : G.Dart, szegedyWalk G σ a b * v b := by rfl

/-- Every arc permutation matrix `N_{\tilde{g}}` fixes the uniform initial state `\mathbf{j}`. -/
@[simp]
theorem arcPermMatrix_mulVec_arcInitialState (g : G ≃g G) :
    arcPermMatrix G g *ᵥ arcInitialState G = arcInitialState G := by ext a; simp

/-- The probability `|(U_σ^τ \mathbf{j})_b|^2` of observing an arc `b : G.Dart` at step `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def arcObsProb (σ : G.Dart → ℝ) (τ : ℕ) (b : G.Dart) : ℝ :=
  ‖((szegedyWalk G σ ^ τ) *ᵥ arcInitialState G) b‖ ^ 2

/-- Definitional expansion of `arcObsProb`. -/
theorem arcObsProb_def (σ : G.Dart → ℝ) (τ : ℕ) (b : G.Dart) :
    arcObsProb G σ τ b = ‖((szegedyWalk G σ ^ τ) *ᵥ arcInitialState G) b‖ ^ 2 := by rfl

@[simp, grind =]
theorem arcObsProb_apply (σ : G.Dart → ℝ) (τ : ℕ) (b : G.Dart) :
    arcObsProb G σ τ b = ‖((szegedyWalk G σ ^ τ) *ᵥ arcInitialState G) b‖ ^ 2 := by rfl

/-- The total success probability `∑_{σ(b) = -1} |(U_σ^τ \mathbf{j})_b|^2` of observing a marked arc
at step `τ`. -/
@[nolint defsWithUnderscore]
noncomputable def arcSuccessProb (σ : G.Dart → ℝ) (τ : ℕ) : ℝ :=
  ∑ b : G.Dart with σ b = -1, arcObsProb G σ τ b

/-- Definitional expansion of `arcSuccessProb`. -/
theorem arcSuccessProb_def (σ : G.Dart → ℝ) (τ : ℕ) :
    arcSuccessProb G σ τ = ∑ b : G.Dart with σ b = -1, arcObsProb G σ τ b := by rfl

@[simp, grind =]
theorem arcSuccessProb_apply (σ : G.Dart → ℝ) (τ : ℕ) :
    arcSuccessProb G σ τ = ∑ b : G.Dart with σ b = -1, arcObsProb G σ τ b := by rfl

/-- For the single-arc sign function `σ_z`, the success probability at time `τ` reduces to
`|(U_{σ_z}^τ \mathbf{j})_z|^2`. -/
theorem arcSuccessProb_singleArcSign (z : G.Dart) (τ : ℕ) :
    arcSuccessProb G (singleArcSign G z) τ = arcObsProb G (singleArcSign G z) τ z := by
  rw [arcSuccessProb_def]
  have hfilt : (Finset.univ.filter fun b : G.Dart ↦ singleArcSign G z b = -1) = {z} := by
    ext b; rw [Finset.mem_filter, Finset.mem_singleton, singleArcSign_apply]
    by_cases h : b = z
    · simp [h]
    · simp [h]; norm_num
  rw [hfilt, Finset.sum_singleton]

/-- Automorphism conjugation of the single-arc oracle matrix: if `g.dartEquiv a = b`, then
`N_{\tilde{g}}^* \mathcal{O}_{σ_b} N_{\tilde{g}} = \mathcal{O}_{σ_a}`. -/
theorem arcPermMatrix_conjTranspose_mul_arcOracleMatrix_singleArcSign
    {a b : G.Dart} {g : G ≃g G} (hg : g.dartEquiv a = b) :
    (arcPermMatrix G g)ᴴ * arcOracleMatrix G (singleArcSign G b) * arcPermMatrix G g =
      arcOracleMatrix G (singleArcSign G a) := by
  rw [arcPermMatrix_conjTranspose]
  ext z w; rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (g.dartEquiv w) (fun c _ hc ↦ by
    rw [arcPermMatrix_apply]; simp only [eq_false hc, ↓reduceIte, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (g.dartEquiv z) (fun c _ hc ↦ by
    have hne : z ≠ g.symm.dartEquiv c := fun h ↦ hc (by
      rw [← dartEquiv_symm' g] at h; exact ((Equiv.eq_symm_apply g.dartEquiv).mp h).symm)
    rw [arcPermMatrix_apply]; simp only [eq_false hne, ↓reduceIte, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  have hz : z = g.symm.dartEquiv (g.dartEquiv z) := by
    rw [← dartEquiv_symm' g]; exact (g.dartEquiv.symm_apply_apply z).symm
  have hzw : g.dartEquiv z = g.dartEquiv w ↔ z = w := g.dartEquiv.injective.eq_iff
  have hzb : g.dartEquiv z = b ↔ z = a := by rw [← hg]; exact g.dartEquiv.injective.eq_iff
  rw [arcPermMatrix_apply, arcOracleMatrix_apply, arcPermMatrix_apply, arcOracleMatrix_apply]
  simp only [eq_true hz, ↓reduceIte, one_mul, mul_one, singleArcSign_apply, hzw, hzb]

private lemma signedBoundary_singleArcSign_mul_arcPermMatrix
    {a b : G.Dart} {g : G ≃g G} (hg : g.dartEquiv a = b) :
    signedBoundary G (singleArcSign G b) * arcPermMatrix G g =
      vertexPermMatrix G g * signedBoundary G (singleArcSign G a) := by
  have horacle : arcOracleMatrix G (singleArcSign G b) * arcPermMatrix G g =
      arcPermMatrix G g * arcOracleMatrix G (singleArcSign G a) := by
    calc arcOracleMatrix G (singleArcSign G b) * arcPermMatrix G g
        = (arcPermMatrix G g * (arcPermMatrix G g)ᴴ) *
            arcOracleMatrix G (singleArcSign G b) * arcPermMatrix G g := by
            rw [arcPermMatrix_conjTranspose, arcPermMatrix_mul_symm, Matrix.one_mul]
      _ = arcPermMatrix G g *
            ((arcPermMatrix G g)ᴴ * arcOracleMatrix G (singleArcSign G b) *
              arcPermMatrix G g) := by simp only [Matrix.mul_assoc]
      _ = arcPermMatrix G g * arcOracleMatrix G (singleArcSign G a) := by
            rw [arcPermMatrix_conjTranspose_mul_arcOracleMatrix_singleArcSign G hg]
  calc signedBoundary G (singleArcSign G b) * arcPermMatrix G g
      = groverBoundary G * (arcOracleMatrix G (singleArcSign G b) * arcPermMatrix G g) := by
          rw [signedBoundary_eq_groverBoundary_mul_arcOracleMatrix, Matrix.mul_assoc]
    _ = (groverBoundary G * arcPermMatrix G g) * arcOracleMatrix G (singleArcSign G a) := by
          rw [horacle, ← Matrix.mul_assoc]
    _ = vertexPermMatrix G g * signedBoundary G (singleArcSign G a) := by
          rw [groverBoundary_mul_arcPermMatrix, Matrix.mul_assoc,
            ← signedBoundary_eq_groverBoundary_mul_arcOracleMatrix]

/-- Automorphism conjugation of the single-arc Szegedy walk matrix: if `g.dartEquiv a = b`, then
`N_{\tilde{g}}^* U_{σ_b} N_{\tilde{g}} = U_{σ_a}`. -/
theorem arcPermMatrix_conjTranspose_mul_szegedyWalk_singleArcSign
    {a b : G.Dart} {g : G ≃g G} (hg : g.dartEquiv a = b) :
    (arcPermMatrix G g)ᴴ * szegedyWalk G (singleArcSign G b) * arcPermMatrix G g =
      szegedyWalk G (singleArcSign G a) := by
  have hd := signedBoundary_singleArcSign_mul_arcPermMatrix G hg
  have hd_conj : (arcPermMatrix G g)ᴴ *
      ((signedBoundary G (singleArcSign G b))ᴴ * signedBoundary G (singleArcSign G b)) *
      arcPermMatrix G g =
      (signedBoundary G (singleArcSign G a))ᴴ * signedBoundary G (singleArcSign G a) := by
    calc (arcPermMatrix G g)ᴴ *
            ((signedBoundary G (singleArcSign G b))ᴴ * signedBoundary G (singleArcSign G b)) *
            arcPermMatrix G g
        = (signedBoundary G (singleArcSign G b) * arcPermMatrix G g)ᴴ *
            (signedBoundary G (singleArcSign G b) * arcPermMatrix G g) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (signedBoundary G (singleArcSign G a))ᴴ *
            ((vertexPermMatrix G g)ᴴ * vertexPermMatrix G g) *
            signedBoundary G (singleArcSign G a) := by
            rw [hd]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (signedBoundary G (singleArcSign G a))ᴴ * signedBoundary G (singleArcSign G a) := by
            rw [vertexPermMatrix_conjTranspose, symm_mul_vertexPermMatrix, Matrix.mul_one]
  have hS : (arcPermMatrix G g)ᴴ * groverShift G = groverShift G * (arcPermMatrix G g)ᴴ := by
    rw [arcPermMatrix_conjTranspose, groverShift_mul_arcPermMatrix]
  calc (arcPermMatrix G g)ᴴ * szegedyWalk G (singleArcSign G b) * arcPermMatrix G g
      = ((arcPermMatrix G g)ᴴ * groverShift G) *
          ((2 : ℂ) •
            ((signedBoundary G (singleArcSign G b))ᴴ * signedBoundary G (singleArcSign G b)) - 1) *
          arcPermMatrix G g := by simp only [szegedyWalk_def, Matrix.mul_assoc]
    _ = groverShift G *
          ((2 : ℂ) •
            ((arcPermMatrix G g)ᴴ *
              ((signedBoundary G (singleArcSign G b))ᴴ * signedBoundary G (singleArcSign G b)) *
              arcPermMatrix G g) -
            (arcPermMatrix G g)ᴴ * arcPermMatrix G g) := by
          rw [hS]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, Matrix.mul_assoc]
    _ = szegedyWalk G (singleArcSign G a) := by
          rw [hd_conj, arcPermMatrix_conjTranspose, symm_mul_arcPermMatrix, szegedyWalk_def]

private lemma arcPermMatrix_conjTranspose_mul_szegedyWalk_singleArcSign_pow
    {a b : G.Dart} {g : G ≃g G} (hg : g.dartEquiv a = b) (τ : ℕ) :
    (arcPermMatrix G g)ᴴ * (szegedyWalk G (singleArcSign G b) ^ τ) * arcPermMatrix G g =
      szegedyWalk G (singleArcSign G a) ^ τ := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    have h1 : arcPermMatrix G g * (arcPermMatrix G g)ᴴ = 1 := by simp
    calc (arcPermMatrix G g)ᴴ *
            (szegedyWalk G (singleArcSign G b) ^ (τ + 1)) * arcPermMatrix G g
        = (arcPermMatrix G g)ᴴ * (szegedyWalk G (singleArcSign G b) ^ τ) *
            (arcPermMatrix G g * (arcPermMatrix G g)ᴴ) *
            szegedyWalk G (singleArcSign G b) * arcPermMatrix G g := by
            rw [pow_succ, h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ((arcPermMatrix G g)ᴴ * (szegedyWalk G (singleArcSign G b) ^ τ) * arcPermMatrix G g) *
            ((arcPermMatrix G g)ᴴ * szegedyWalk G (singleArcSign G b) * arcPermMatrix G g) := by
            simp only [Matrix.mul_assoc]
      _ = szegedyWalk G (singleArcSign G a) ^ (τ + 1) := by
            rw [ih, arcPermMatrix_conjTranspose_mul_szegedyWalk_singleArcSign G hg, pow_succ]

/-- Automorphism invariance of the marked-arc probability amplitude: if `g.dartEquiv a = b`, then
`(U_{σ_a}^τ \mathbf{j})_a = (U_{σ_b}^τ \mathbf{j})_b` for every step `τ : ℕ`. -/
theorem szegedyWalk_singleArcSign_pow_mulVec_arcInitialState_eq
    {a b : G.Dart} {g : G ≃g G} (hg : g.dartEquiv a = b) (τ : ℕ) :
    ((szegedyWalk G (singleArcSign G a) ^ τ) *ᵥ arcInitialState G) a =
      ((szegedyWalk G (singleArcSign G b) ^ τ) *ᵥ arcInitialState G) b := by
  rw [← arcPermMatrix_conjTranspose_mul_szegedyWalk_singleArcSign_pow G hg τ,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, arcPermMatrix_mulVec_arcInitialState,
    arcPermMatrix_conjTranspose, arcPermMatrix_mulVec_apply]
  have h1 : g.symm.symm.dartEquiv a = b := hg
  rw [h1]

/-- Automorphism invariance of the single-arc search success probability: if `g.dartEquiv a = b`,
then `|(U_{σ_a}^τ \mathbf{j})_a|^2 = |(U_{σ_b}^τ \mathbf{j})_b|^2` for every step `τ : ℕ`. -/
theorem norm_sq_szegedyWalk_singleArcSign_pow_mulVec_arcInitialState_eq
    {a b : G.Dart} {g : G ≃g G} (hg : g.dartEquiv a = b) (τ : ℕ) :
    ‖((szegedyWalk G (singleArcSign G a) ^ τ) *ᵥ arcInitialState G) a‖ ^ 2 =
      ‖((szegedyWalk G (singleArcSign G b) ^ τ) *ᵥ arcInitialState G) b‖ ^ 2 := by
  rw [szegedyWalk_singleArcSign_pow_mulVec_arcInitialState_eq G hg τ]

end SzegedyWalkSearch

/-! ### 3. Section 3 — Arc-Transitivity and Orbit Invariance (Corollary 3.5) -/

section ArcTransitive

variable {V : Type*} (G : SimpleGraph V)

/-- A graph `G` is arc-transitive if its symmetric arc set `G.Dart` is nonempty and its
automorphism group `G ≃g G` acts pretransitively on `G.Dart` (i.e., `G.Dart` forms a single
`Aut(G)`-orbit). -/
@[nolint defsWithUnderscore]
def IsArcTransitive : Prop :=
  Nonempty G.Dart ∧ MulAction.IsPretransitive (G ≃g G) G.Dart

@[simp, grind =]
theorem isArcTransitive_iff :
    IsArcTransitive G ↔ Nonempty G.Dart ∧ MulAction.IsPretransitive (G ≃g G) G.Dart := Iff.rfl

/-- Elementwise characterization of `IsArcTransitive`: `G.Dart` is nonempty and for any
`a, b : G.Dart`, there exists `g : G ≃g G` with `g.dartEquiv a = b`. -/
theorem isArcTransitive_iff_exists_dartEquiv :
    IsArcTransitive G ↔ Nonempty G.Dart ∧ ∀ a b : G.Dart, ∃ g : G ≃g G, g.dartEquiv a = b :=
  ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun a b ↦ h.exists_smul_eq a b⟩,
    fun ⟨hne, h⟩ ↦ ⟨hne, ⟨fun a b ↦ h a b⟩⟩⟩

/-- Canonical equivalence between `1`-arcs `G.SArc 1` (from `PaperLib`) and `G.Dart`. -/
@[nolint defsWithUnderscore]
def sArcOneEquivDart : G.SArc 1 ≃ G.Dart where
  toFun γ := ⟨(γ 0, γ 1), γ.adj_castSucc_succ 0⟩
  invFun d :=
    SimpleGraph.SArc.mk (fun i : Fin 2 ↦ if i = 0 then d.fst else d.snd)
      ⟨fun i ↦ by fin_cases i; exact d.adj, fun i j hij ↦ by omega⟩
  left_inv γ := by
    ext i
    fin_cases i <;> rfl
  right_inv d := by
    ext <;> rfl

/-- Equivariance of `sArcOneEquivDart` under the automorphism action of `g : G ≃g G`. -/
theorem sArcOneEquivDart_iso_smul (g : G ≃g G) (γ : G.SArc 1) :
    sArcOneEquivDart G (g • γ) = g.dartEquiv (sArcOneEquivDart G γ) := by
  ext <;> rfl

/-- Any graph satisfying PaperLib's `SimpleGraph.IsSArcTransitive G 1` satisfies
`IsArcTransitive G`. -/
theorem IsSArcTransitive.isArcTransitive {G : SimpleGraph V} (hG : G.IsSArcTransitive 1) :
    IsArcTransitive G := by
  rw [isArcTransitive_iff_exists_dartEquiv]
  rw [SimpleGraph.isSArcTransitive_iff, SimpleGraph.isGroupSArcTransitive_iff] at hG
  rcases hG with ⟨_, ⟨γ₀⟩, _, htrans⟩
  refine ⟨⟨sArcOneEquivDart G γ₀⟩, fun a b ↦ ?_⟩
  obtain ⟨⟨g, _⟩, hg⟩ :=
    htrans.exists_smul_eq ((sArcOneEquivDart G).symm a) ((sArcOneEquivDart G).symm b)
  refine ⟨g, ?_⟩
  have hsmul :
      (⟨g, trivial⟩ : (⊤ : Subgroup (G ≃g G))) • (sArcOneEquivDart G).symm a =
        g • (sArcOneEquivDart G).symm a :=
    SimpleGraph.SArc.ext fun _ ↦ rfl
  have h1 : sArcOneEquivDart G (g • (sArcOneEquivDart G).symm a) = b := by
    rw [← hsmul, hg, (sArcOneEquivDart G).apply_symm_apply]
  rwa [sArcOneEquivDart_iso_smul, (sArcOneEquivDart G).apply_symm_apply] at h1

/-- Compatibility equivalence identifying `IsArcTransitive G` with PaperLib's
`G.IsSArcTransitive 1` on any graph without isolated vertices. -/
theorem isArcTransitive_iff_isSArcTransitive_of_forall_exists_adj
    (hne : ∀ x : V, ∃ y : V, G.Adj x y) :
    IsArcTransitive G ↔ G.IsSArcTransitive 1 := by
  refine ⟨fun hG ↦ ?_, IsSArcTransitive.isArcTransitive⟩
  rw [isArcTransitive_iff_exists_dartEquiv] at hG
  rcases hG with ⟨⟨d₀⟩, htrans⟩
  rw [SimpleGraph.isSArcTransitive_iff, SimpleGraph.isGroupSArcTransitive_iff]
  refine ⟨le_rfl, ⟨(sArcOneEquivDart G).symm d₀⟩, ⟨fun x y ↦ ?_⟩, ⟨fun γ₁ γ₂ ↦ ?_⟩⟩
  · obtain ⟨x', hx'⟩ := hne x
    obtain ⟨y', hy'⟩ := hne y
    obtain ⟨g, hg⟩ := htrans ⟨(x, x'), hx'⟩ ⟨(y, y'), hy'⟩
    refine ⟨⟨g, trivial⟩, ?_⟩
    exact congrArg (fun d : G.Dart ↦ d.fst) hg
  · obtain ⟨g, hg⟩ := htrans (sArcOneEquivDart G γ₁) (sArcOneEquivDart G γ₂)
    refine ⟨⟨g, trivial⟩, (sArcOneEquivDart G).injective ?_⟩
    have hsmul : (⟨g, trivial⟩ : (⊤ : Subgroup (G ≃g G))) • γ₁ = g • γ₁ :=
      SimpleGraph.SArc.ext fun _ ↦ rfl
    rw [hsmul, sArcOneEquivDart_iso_smul, hg]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- If `a` belongs to the `(G ≃g G)`-orbit of `b`, then marking `a` and marking `b` yield equal
search success probabilities at every step `τ : ℕ`. -/
theorem norm_sq_szegedyWalk_singleArcSign_eq_of_mem_orbit
    {a b : G.Dart} (h : a ∈ MulAction.orbit (G ≃g G) b) (τ : ℕ) :
    ‖((szegedyWalk G (singleArcSign G a) ^ τ) *ᵥ arcInitialState G) a‖ ^ 2 =
      ‖((szegedyWalk G (singleArcSign G b) ^ τ) *ᵥ arcInitialState G) b‖ ^ 2 := by
  rcases MulAction.mem_orbit_iff.mp h with ⟨g, hg⟩
  exact (norm_sq_szegedyWalk_singleArcSign_pow_mulVec_arcInitialState_eq G hg τ).symm

/-- If `a` and `b` lie in the same `(G ≃g G)`-orbit of `G.Dart`, then marking `a` and marking `b`
yield equal search success probabilities at every step `τ : ℕ`. -/
theorem norm_sq_szegedyWalk_singleArcSign_eq_of_orbit_eq
    {a b : G.Dart} (h : MulAction.orbit (G ≃g G) a = MulAction.orbit (G ≃g G) b) (τ : ℕ) :
    ‖((szegedyWalk G (singleArcSign G a) ^ τ) *ᵥ arcInitialState G) a‖ ^ 2 =
      ‖((szegedyWalk G (singleArcSign G b) ^ τ) *ᵥ arcInitialState G) b‖ ^ 2 :=
  norm_sq_szegedyWalk_singleArcSign_eq_of_mem_orbit G (h ▸ MulAction.mem_orbit_self a) τ

variable {G} in
/-- On an arc-transitive graph `G`, the single-arc search success probability
`|(U_{σ_a}^τ \mathbf{j})_a|^2` is independent of the choice of marked arc `a`. -/
theorem IsArcTransitive.norm_sq_szegedyWalk_singleArcSign_eq
    (hG : IsArcTransitive G) (a b : G.Dart) (τ : ℕ) :
    ‖((szegedyWalk G (singleArcSign G a) ^ τ) *ᵥ arcInitialState G) a‖ ^ 2 =
      ‖((szegedyWalk G (singleArcSign G b) ^ τ) *ᵥ arcInitialState G) b‖ ^ 2 := by
  obtain ⟨g, hg⟩ := hG.2.exists_smul_eq a b
  exact norm_sq_szegedyWalk_singleArcSign_pow_mulVec_arcInitialState_eq G hg τ

end ArcTransitive

end Papers.arxiv_2604_19134
