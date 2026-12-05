module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megan Masters, "Computations of
   $\tilde{A}_2$ Bruhat intervals via shadows", arXiv:2607.21054,
   https://arxiv.org/abs/2607.21054. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.GalleryShadow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coxeter.Length
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import TauCeti.GroupTheory.Coxeter.Bruhat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Affine Coxeter Group `Ã₂`, Its Euclidean Realization, and Normal Forms

This module defines the affine Coxeter system of type `Ã₂`, its root system `Φ` of type `A₂` in the
hyperplane `E = {(v₁, v₂, v₃) ∈ ℝ³ | v₁ + v₂ + v₃ = 0}`, orthogonal and affine reflections, finite
and affine Weyl groups `A₂` and `Ã₂`, fundamental alcoves and barycenters, increasing/decreasing
generator words `γᵢ(n)` and `δⱼ(m)`, normal forms `γᵢ(ν) δ_{i+ν+1}(μ)`, and the explicit group
isomorphism between the abstract Coxeter group `Ã₂` and the Euclidean affine Weyl group.

## Main declarations

- `Papers.arxiv_2607_21054.coxeterMatrixATilde2`, `W`, `cs`, `s`: the Coxeter system of type
  `Ã₂` with simple reflections `s₀, s₁, s₂` indexed by `ZMod 3`.
- `Papers.arxiv_2607_21054.E`, `rootAlpha`, `rootBeta`, `rootAlphaBeta`, `rootSystemPhi`,
  `coroot`, `linearHyperplane`, `orthRefl`, `weylGroupA2`: the `A₂` root system and finite Weyl
  group in `E ⊂ ℝ³`.
- `Papers.arxiv_2607_21054.affineHyperplane`, `affineRefl`, `affineWeylGroupA2`: affine
  hyperplanes `H_{γ, k}`, affine reflections `s_{α; k}`, and the affine Weyl group `Ã₂`.
- `Papers.arxiv_2607_21054.fundamentalAlcove`, `closedFundamentalAlcove`, `barycenter0`,
  `toAffineWeyl`, `barycenter`, `alcove`, `closedAlcove`: geometric realization on `E`.
- `Papers.arxiv_2607_21054.gammaWord`, `deltaWord`, `IsIncreasingWord`, `IsDecreasingWord`,
  `normalFormWord`, `IsDownwardsFacing`, `IsUpwardsFacing`: word families and alcove orientations.
- `Papers.arxiv_2607_21054.exists_normalFormWord`: every non-identity `w ∈ Ã₂` is represented
  by a word `γᵢ(ν) δ_{i+ν+1}(μ)` with `ν > 0` (`cover`).
- `Papers.arxiv_2607_21054.coxeterEquivAffineWeyl`: isomorphism `W ≃* affineWeylGroupA2`.
- `Papers.arxiv_2607_21054.Sh`, `Papers.arxiv_2607_21054.mem_Sh_iff_bruhatLE`: trivial shadows
  in `Ã₂` specialized from `CoxeterSystem.trivialShadow`.

## Source correspondence

- `Shadows.tex` (`arXiv:2607.21054`): Section 2.1 (`roots`,
  `typepreserved`, `walls`, Ronan Prop. 2.6, root system `A₂`, finite & affine Weyl groups),
  Section 2.2 (galleries & shadows), Section 3 (`downwards`/`upwards`, `γᵢ(n)`, `δⱼ(m)`), and
  Section 4.1 (`cover`).

## Formalization Notes

None in the definitions and statements formalized in this module.
-/

public section

namespace Papers.arxiv_2607_21054

/-! ### The Coxeter system of type `Ã₂` -/

/-- The Coxeter matrix of affine type `Ã₂` on generator indices `ZMod 3`: diagonal entries `1` and
off-diagonal entries `3`. -/
def coxeterMatrixATilde2 : CoxeterMatrix (ZMod 3) where
  M := Matrix.of fun i j : ZMod 3 ↦ if i = j then 1 else 3
  isSymm := by
    ext i j
    simp [eq_comm]
  diagonal i := by simp
  off_diagonal i j h := by simp [h]

theorem coxeterMatrixATilde2_apply (i j : ZMod 3) :
    coxeterMatrixATilde2 i j = if i = j then 1 else 3 := by rfl

theorem coxeterMatrixATilde2_diag (i : ZMod 3) :
    coxeterMatrixATilde2 i i = 1 := by
  simp

theorem coxeterMatrixATilde2_off_diag {i j : ZMod 3} (h : i ≠ j) :
    coxeterMatrixATilde2 i j = 3 := by
  simp [coxeterMatrixATilde2_apply, h]

/-- The affine Coxeter group `Ã₂ = ⟨s₀, s₁, s₂ | sᵢ² = 1, (sᵢ sⱼ)³ = 1⟩`. -/
abbrev W : Type := coxeterMatrixATilde2.Group

/-- The canonical Coxeter system for `Ã₂`. -/
def cs : CoxeterSystem coxeterMatrixATilde2 W :=
  coxeterMatrixATilde2.toCoxeterSystem

/-- The simple reflection `sᵢ ∈ Ã₂` for `i ∈ ZMod 3`. -/
def s (i : ZMod 3) : W :=
  cs.simple i

theorem s_def (i : ZMod 3) : s i = cs.simple i := by rfl

@[simp]
theorem s_mul_self (i : ZMod 3) : s i * s i = 1 :=
  cs.simple_mul_simple_self i

@[simp]
theorem s_sq (i : ZMod 3) : s i ^ 2 = 1 :=
  cs.simple_sq i

@[simp]
theorem inv_s (i : ZMod 3) : (s i)⁻¹ = s i :=
  cs.inv_simple i

@[simp]
theorem mul_s_cancel_right (w : W) (i : ZMod 3) : w * s i * s i = w :=
  cs.simple_mul_simple_cancel_right i

@[simp]
theorem s_mul_cancel_left (i : ZMod 3) (w : W) : s i * (s i * w) = w :=
  cs.simple_mul_simple_cancel_left i

/-- The braid relation `sᵢ sⱼ sᵢ = sⱼ sᵢ sⱼ` for `i ≠ j` in `Ã₂`. -/
theorem s_braid {i j : ZMod 3} (h : i ≠ j) : s i * s j * s i = s j * s i * s j := by
  have hbw := cs.wordProd_braidWord_eq i j
  have hm : coxeterMatrixATilde2 i j = 3 := coxeterMatrixATilde2_off_diag h
  have hm' : coxeterMatrixATilde2 j i = 3 := coxeterMatrixATilde2_off_diag h.symm
  simp only [CoxeterSystem.braidWord, hm, hm', CoxeterSystem.alternatingWord,
    CoxeterSystem.wordProd_concat, CoxeterSystem.wordProd_nil, one_mul] at hbw
  simpa [s_def, mul_assoc] using hbw.symm

/-- The Coxeter relation `(sᵢ sⱼ)³ = 1` for `i ≠ j` in `Ã₂`. -/
theorem s_mul_s_cube {i j : ZMod 3} (h : i ≠ j) : (s i * s j) ^ 3 = 1 := by
  have hp := cs.simple_mul_simple_pow i j
  rw [coxeterMatrixATilde2_off_diag h] at hp
  exact hp

/-- Cyclic diagram automorphism of `Ã₂` shifting `sᵢ ↦ s_{i + k}`. -/
noncomputable def shiftAut (k : ZMod 3) : W ≃* W :=
  let φ : ZMod 3 → W →* W := fun c ↦
    cs.lift ⟨fun i ↦ s (i + c), by
      intro i j
      by_cases h : i = j
      · subst h; simp
      · have h' : i + c ≠ j + c := fun heq ↦ h (add_right_cancel heq)
        rw [coxeterMatrixATilde2_off_diag h]
        exact s_mul_s_cube h'⟩
  { toFun := φ k
    invFun := φ (-k)
    left_inv := fun w ↦ by
      have hcomp : (φ (-k)).comp (φ k) = MonoidHom.id W := by
        apply cs.ext_simple
        intro i
        simp [φ, s_def]
      exact DFunLike.congr_fun hcomp w
    right_inv := fun w ↦ by
      have hcomp : (φ k).comp (φ (-k)) = MonoidHom.id W := by
        apply cs.ext_simple
        intro i
        simp [φ, s_def]
      exact DFunLike.congr_fun hcomp w
    map_mul' := (φ k).map_mul' }

@[simp]
theorem shiftAut_simple (k i : ZMod 3) : shiftAut k (s i) = s (i + k) := by
  simp [shiftAut, s_def]

@[simp]
theorem shiftAut_wordProd (k : ZMod 3) (ω : List (ZMod 3)) :
    shiftAut k (cs.wordProd ω) = cs.wordProd (ω.map (· + k)) := by
  induction ω with
  | nil => simp [cs.wordProd_nil]
  | cons a t ih => simp [cs.wordProd_cons, ← s_def, ih]

/-- Diagram involution of `Ã₂` swapping `s₁ ↔ s₂` and fixing `s₀`. -/
noncomputable def swap12Aut : W ≃* W :=
  let φ : W →* W :=
    cs.lift ⟨fun i ↦ s (-i), by
      intro i j
      by_cases h : i = j
      · subst h; simp
      · have h' : -i ≠ -j := fun heq ↦ h (neg_inj.mp heq)
        rw [coxeterMatrixATilde2_off_diag h]
        exact s_mul_s_cube h'⟩
  { toFun := φ
    invFun := φ
    left_inv := fun w ↦ by
      have hcomp : φ.comp φ = MonoidHom.id W := by
        apply cs.ext_simple
        intro i
        simp [φ, s_def]
      exact DFunLike.congr_fun hcomp w
    right_inv := fun w ↦ by
      have hcomp : φ.comp φ = MonoidHom.id W := by
        apply cs.ext_simple
        intro i
        simp [φ, s_def]
      exact DFunLike.congr_fun hcomp w
    map_mul' := φ.map_mul' }

@[simp]
theorem swap12Aut_simple (i : ZMod 3) : swap12Aut (s i) = s (-i) := by
  simp [swap12Aut, s_def]

/-! ### Increasing/decreasing words and alcove orientation -/

/-- An alcove `w ∈ Ã₂` is downwards facing if `ℓ(w)` is even. -/
def IsDownwardsFacing (w : W) : Prop :=
  Even (cs.length w)

/-- An alcove `w ∈ Ã₂` is upwards facing if `ℓ(w)` is odd. -/
def IsUpwardsFacing (w : W) : Prop :=
  Odd (cs.length w)

theorem isDownwardsFacing_iff (w : W) : IsDownwardsFacing w ↔ Even (cs.length w) := by rfl

theorem isUpwardsFacing_iff (w : W) : IsUpwardsFacing w ↔ Odd (cs.length w) := by rfl

theorem isUpwardsFacing_iff_not_isDownwardsFacing (w : W) :
    IsUpwardsFacing w ↔ ¬IsDownwardsFacing w := by
  simp [isUpwardsFacing_iff, isDownwardsFacing_iff, Nat.not_even_iff_odd]

/-- The increasing word `γᵢ(n) = sᵢ s_{i+1} s_{i+2} ⋯` of length `n` starting at `i` (mod 3). -/
def gammaWord (i : ZMod 3) : ℕ → List (ZMod 3)
  | 0 => []
  | n + 1 => i :: gammaWord (i + 1) n

/-- The decreasing word `δⱼ(m) = sⱼ s_{j-1} s_{j-2} ⋯` of length `m` starting at `j` (mod 3). -/
def deltaWord (j : ZMod 3) : ℕ → List (ZMod 3)
  | 0 => []
  | m + 1 => j :: deltaWord (j - 1) m

/-- A word is increasing if it has the form `γᵢ(n)` for some `i` and `n`. -/
def IsIncreasingWord (ω : List (ZMod 3)) : Prop :=
  ∃ i : ZMod 3, ω = gammaWord i ω.length

/-- A word is decreasing if it has the form `δⱼ(m)` for some `j` and `m`. -/
def IsDecreasingWord (ω : List (ZMod 3)) : Prop :=
  ∃ j : ZMod 3, ω = deltaWord j ω.length

@[simp]
theorem gammaWord_zero (i : ZMod 3) : gammaWord i 0 = [] := by rfl

@[simp]
theorem gammaWord_succ (i : ZMod 3) (n : ℕ) :
    gammaWord i (n + 1) = i :: gammaWord (i + 1) n := by rfl

@[simp]
theorem deltaWord_zero (j : ZMod 3) : deltaWord j 0 = [] := by rfl

@[simp]
theorem deltaWord_succ (j : ZMod 3) (m : ℕ) :
    deltaWord j (m + 1) = j :: deltaWord (j - 1) m := by rfl

@[simp]
theorem length_gammaWord (i : ZMod 3) (n : ℕ) : (gammaWord i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [ih]

@[simp]
theorem length_deltaWord (j : ZMod 3) (m : ℕ) : (deltaWord j m).length = m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih => simp [ih]

theorem gammaWord_add (i : ZMod 3) (a b : ℕ) :
    gammaWord i (a + b) = gammaWord i a ++ gammaWord (i + a) b := by
  induction a generalizing i with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, gammaWord_succ, ih (i + 1), gammaWord_succ, List.cons_append]
    rw [show i + 1 + (a : ZMod 3) = i + ((a + 1 : ℕ) : ZMod 3) by push_cast; ring]

theorem deltaWord_add (j : ZMod 3) (a b : ℕ) :
    deltaWord j (a + b) = deltaWord j a ++ deltaWord (j - a) b := by
  induction a generalizing j with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, deltaWord_succ, ih (j - 1), deltaWord_succ, List.cons_append]
    rw [show j - 1 - (a : ZMod 3) = j - ((a + 1 : ℕ) : ZMod 3) by push_cast; ring]

theorem gammaWord_succ_right (i : ZMod 3) (n : ℕ) :
    gammaWord i (n + 1) = gammaWord i n ++ [i + n] := by
  simpa using gammaWord_add i n 1

theorem deltaWord_succ_right (j : ZMod 3) (m : ℕ) :
    deltaWord j (m + 1) = deltaWord j m ++ [j - m] := by
  simpa using deltaWord_add j m 1

theorem map_add_gammaWord (i k : ZMod 3) (n : ℕ) :
    (gammaWord i n).map (· + k) = gammaWord (i + k) n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [gammaWord_succ, List.map_cons, ih]
    congr 2
    ring

theorem map_add_deltaWord (j k : ZMod 3) (m : ℕ) :
    (deltaWord j m).map (· + k) = deltaWord (j + k) m := by
  induction m generalizing j with
  | zero => rfl
  | succ m ih =>
    simp only [deltaWord_succ, List.map_cons, ih]
    congr 2
    ring

/-- The standard normal-form word `γᵢ(ν) δ_{i+ν+1}(μ)`. -/
def normalFormWord (i : ZMod 3) (ν μ : ℕ) : List (ZMod 3) :=
  gammaWord i ν ++ deltaWord (i + ν + 1) μ

theorem normalFormWord_def (i : ZMod 3) (ν μ : ℕ) :
    normalFormWord i ν μ = gammaWord i ν ++ deltaWord (i + ν + 1) μ := by rfl

@[simp]
theorem length_normalFormWord (i : ZMod 3) (ν μ : ℕ) :
    (normalFormWord i ν μ).length = ν + μ := by
  simp [normalFormWord_def]

/-! ### Algebraic slide rules and normal-form covering (Lemma `cover`) -/

private theorem zmod3_two_eq_neg_one : (2 : ZMod 3) = -1 := by decide

private theorem zmod3_three_eq_zero : (3 : ZMod 3) = 0 := by decide

private theorem deltaWord_even_slide (a : ZMod 3) :
    ∀ t : ℕ, cs.wordProd (deltaWord a (2 * (t + 1))) * s (a - (2 * (t + 1) : ℕ) - 1) =
      s (a - 1) * s a * cs.wordProd (deltaWord (a - 1) (2 * t + 1))
  | 0 => by
    have hneq : a ≠ a - 1 := by
      intro h
      have : (1 : ZMod 3) = 0 := by linear_combination h
      exact absurd this (by decide)
    have hidx : a - ((2 * (0 + 1) : ℕ) : ZMod 3) - 1 = a := by
      have : (2 : ZMod 3) + 1 = 0 := by decide
      calc a - ((2 * (0 + 1) : ℕ) : ZMod 3) - 1 = a - ((2 : ZMod 3) + 1) := by push_cast; ring
        _ = a := by rw [this, sub_zero]
    simp only [Nat.zero_add, hidx, deltaWord_succ, deltaWord_zero,
      cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def]
    rw [← mul_assoc]
    exact s_braid hneq
  | t + 1 => by
    have hsplit : 2 * (t + 1 + 1) = 2 * (t + 1) + 2 := by omega
    rw [hsplit, deltaWord_add, cs.wordProd_append]
    set m : ℕ := 2 * (t + 1)
    have hm_idx : a - ((m + 2 : ℕ) : ZMod 3) - 1 = a - (m : ZMod 3) := by
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc a - ((m + 2 : ℕ) : ZMod 3) - 1 = a - (m : ZMod 3) - (3 : ZMod 3) := by push_cast; ring
        _ = a - (m : ZMod 3) := by rw [h3, sub_zero]
    have hneq : a - (m : ZMod 3) ≠ a - (m : ZMod 3) - 1 := by
      intro h
      have : (1 : ZMod 3) = 0 := by linear_combination h
      exact absurd this (by decide)
    have htail : cs.wordProd (deltaWord (a - m) 2) * s (a - (m : ZMod 3)) =
        s (a - (m : ZMod 3) - 1) * s (a - (m : ZMod 3)) * s (a - (m : ZMod 3) - 1) := by
      simp only [deltaWord_succ, deltaWord_zero, cs.wordProd_cons, cs.wordProd_nil, mul_one,
        ← s_def]
      exact s_braid hneq
    rw [hm_idx, mul_assoc, htail, ← mul_assoc, ← mul_assoc]
    have ih := deltaWord_even_slide a t
    have hm_def : m = 2 * (t + 1) := rfl
    rw [← hm_def] at ih
    rw [ih]
    have hstep2 : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hstep2, deltaWord_add (a - 1) (2 * t + 1) 2, cs.wordProd_append]
    have ha1 : (a - 1) - ((2 * t + 1 : ℕ) : ZMod 3) = a - ((2 * (t + 1) : ℕ) : ZMod 3) := by
      push_cast; ring
    rw [ha1, ← hm_def]
    simp only [deltaWord_succ, deltaWord_zero, cs.wordProd_cons, cs.wordProd_nil, mul_one,
      ← s_def, mul_assoc]

private theorem deltaWord_odd_slide (a : ZMod 3) :
    ∀ t : ℕ, cs.wordProd (deltaWord a (2 * t + 1)) * s (a - (2 * t + 1 : ℕ) - 1) =
      s a * s (a + 1) * cs.wordProd (deltaWord (a - 1) (2 * t))
  | 0 => by
    have hidx : a - ((2 * 0 + 1 : ℕ) : ZMod 3) - 1 = a + 1 := by
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc a - ((2 * 0 + 1 : ℕ) : ZMod 3) - 1 = a + 1 - (3 : ZMod 3) := by push_cast; ring
        _ = a + 1 := by rw [h3, sub_zero]
    rw [hidx]
    simp [← s_def]
  | t + 1 => by
    have hsplit : 2 * (t + 1) + 1 = (2 * t + 1) + 2 := by omega
    rw [hsplit, deltaWord_add, cs.wordProd_append]
    set m : ℕ := 2 * t + 1
    have hm_idx : a - ((m + 2 : ℕ) : ZMod 3) - 1 = a - (m : ZMod 3) := by
      have h3 : (3 : ZMod 3) = 0 := by decide
      calc a - ((m + 2 : ℕ) : ZMod 3) - 1 = a - (m : ZMod 3) - (3 : ZMod 3) := by push_cast; ring
        _ = a - (m : ZMod 3) := by rw [h3, sub_zero]
    have hneq : a - (m : ZMod 3) ≠ a - (m : ZMod 3) - 1 := by
      intro h
      have : (1 : ZMod 3) = 0 := by linear_combination h
      exact absurd this (by decide)
    have htail : cs.wordProd (deltaWord (a - m) 2) * s (a - (m : ZMod 3)) =
        s (a - (m : ZMod 3) - 1) * s (a - (m : ZMod 3)) * s (a - (m : ZMod 3) - 1) := by
      simp only [deltaWord_succ, deltaWord_zero, cs.wordProd_cons, cs.wordProd_nil, mul_one,
        ← s_def]
      exact s_braid hneq
    rw [hm_idx, mul_assoc, htail, ← mul_assoc, ← mul_assoc]
    have ih := deltaWord_odd_slide a t
    have hm_def : m = 2 * t + 1 := rfl
    rw [← hm_def] at ih
    rw [ih]
    have hstep2 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [hstep2, deltaWord_add (a - 1) (2 * t) 2, cs.wordProd_append]
    have ha1 : (a - 1) - ((2 * t : ℕ) : ZMod 3) = a - ((2 * t + 1 : ℕ) : ZMod 3) := by
      push_cast; ring
    rw [ha1, ← hm_def]
    simp only [deltaWord_succ, deltaWord_zero, cs.wordProd_cons, cs.wordProd_nil, mul_one,
      ← s_def, mul_assoc]

/-- Right-multiplication slide rule for even `μ > 0`:
`γᵢ(ν) δ_{i+ν+1}(2t+2) s_{i+ν-(2t+2)} = γᵢ(ν+2) δ_{i+ν+3}(2t+1)`. -/
theorem wordProd_normalFormWord_mul_even (i : ZMod 3) (ν t : ℕ) :
    cs.wordProd (normalFormWord i ν (2 * (t + 1))) * s (i + ν - (2 * (t + 1) : ℕ)) =
      cs.wordProd (normalFormWord i (ν + 2) (2 * t + 1)) := by
  rw [normalFormWord_def, normalFormWord_def, cs.wordProd_append, cs.wordProd_append, mul_assoc]
  have harg : i + ν - (2 * (t + 1) : ℕ) = (i + ν + 1) - (2 * (t + 1) : ℕ) - 1 := by ring
  rw [harg, deltaWord_even_slide (i + ν + 1) t]
  have h1 : i + ν + 1 - 1 = i + ν := by ring
  have h2 : i + ((ν + 2 : ℕ) : ZMod 3) + 1 = i + ν := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc i + ((ν + 2 : ℕ) : ZMod 3) + 1 = i + ν + (3 : ZMod 3) := by push_cast; ring
      _ = i + ν := by rw [h3, add_zero]
  rw [h1, h2, gammaWord_add i ν 2, cs.wordProd_append]
  simp only [gammaWord_succ, gammaWord_zero, cs.wordProd_cons, cs.wordProd_nil, mul_one,
    ← s_def, mul_assoc]

/-- Right-multiplication slide rule for `ν = 2` and odd `μ`:
`γᵢ(2) δᵢ(2t+1) s_{i+2-(2t+1)} = γ_{i+1}(1) δᵢ(2t+1)`. -/
theorem wordProd_normalFormWord_two_mul_odd (i : ZMod 3) (t : ℕ) :
    cs.wordProd (normalFormWord i 2 (2 * t + 1)) * s (i + 2 - (2 * t + 1 : ℕ)) =
      cs.wordProd (normalFormWord (i + 1) 1 (2 * t + 1)) := by
  rw [normalFormWord_def, normalFormWord_def, cs.wordProd_append, cs.wordProd_append, mul_assoc]
  have ha : i + (2 : ℕ) + 1 = i := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc i + (2 : ℕ) + 1 = i + (3 : ZMod 3) := by push_cast; ring
      _ = i := by rw [h3, add_zero]
  have harg : i + 2 - (2 * t + 1 : ℕ) = i - (2 * t + 1 : ℕ) - 1 := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc i + 2 - (2 * t + 1 : ℕ) = i - (2 * t + 1 : ℕ) - 1 + (3 : ZMod 3) := by push_cast; ring
      _ = i - (2 * t + 1 : ℕ) - 1 := by rw [h3, add_zero]
  have hneq : i ≠ i + 1 := by
    intro h
    have : (1 : ZMod 3) = 0 := by linear_combination -h
    exact absurd this (by decide)
  have hb : (i + 1) + (1 : ℕ) + 1 = i := by
    have h3 : (3 : ZMod 3) = 0 := by decide
    calc (i + 1) + (1 : ℕ) + 1 = i + (3 : ZMod 3) := by push_cast; ring
      _ = i := by rw [h3, add_zero]
  rw [ha, harg, deltaWord_odd_slide i t, hb]
  simp only [gammaWord_succ, gammaWord_zero, cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def]
  rw [deltaWord_succ i (2 * t), cs.wordProd_cons, ← s_def]
  calc
    s i * s (i + 1) * (s i * s (i + 1) * cs.wordProd (deltaWord (i - 1) (2 * t)))
        = (s i * s (i + 1) * s i) * s (i + 1) * cs.wordProd (deltaWord (i - 1) (2 * t)) := by
          simp only [mul_assoc]
    _ = (s (i + 1) * s i * s (i + 1)) * s (i + 1) * cs.wordProd (deltaWord (i - 1) (2 * t)) := by
          rw [s_braid hneq]
    _ = s (i + 1) * (s i * (s (i + 1) * (s (i + 1) *
          cs.wordProd (deltaWord (i - 1) (2 * t))))) := by
          simp only [mul_assoc]
    _ = s (i + 1) * (s i * cs.wordProd (deltaWord (i - 1) (2 * t))) := by
          rw [s_mul_cancel_left]

/-- Every non-identity element of `Ã₂` can be written in the form `γᵢ(ν) δ_{i+ν+1}(μ)` with
`ν > 0` and `μ ≥ 0` (`Shadows.tex`, Lemma `cover`). -/
theorem exists_normalFormWord (w : W) (hw : w ≠ 1) :
    ∃ (i : ZMod 3) (ν μ : ℕ), 0 < ν ∧ w = cs.wordProd (normalFormWord i ν μ) := by
  suffices h : w = 1 ∨ ∃ (i : ZMod 3) (ν μ : ℕ), 0 < ν ∧ w = cs.wordProd (normalFormWord i ν μ) from
    h.resolve_left hw
  refine cs.simple_induction_right
    (p := fun x ↦ x = 1 ∨ ∃ (i : ZMod 3) (ν μ : ℕ), 0 < ν ∧ x = cs.wordProd (normalFormWord i ν μ))
    w (Or.inl rfl) ?_
  intro x k ih
  change x * s k = 1 ∨
    ∃ (i : ZMod 3) (ν μ : ℕ), 0 < ν ∧ x * s k = cs.wordProd (normalFormWord i ν μ)
  have hz3 : ∀ d : ZMod 3, d = 0 ∨ d = 1 ∨ d = 2 := by
    intro d
    fin_cases d
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases ih with rfl | ⟨i, ν, μ, hν, rfl⟩
  · right
    refine ⟨k, 1, 0, Nat.one_pos, ?_⟩
    simp [normalFormWord_def, ← s_def]
  · cases μ with
    | zero =>
      have hk3 : k = i + ν ∨ k = i + ν - 1 ∨ k = i + ν + 1 := by
        rcases hz3 (k - (i + ν)) with h | h | h
        · left; linear_combination h
        · right; right; linear_combination h
        · right; left
          have h2 : (2 : ZMod 3) = -1 := by decide
          rw [h2] at h; linear_combination h
      rcases hk3 with rfl | rfl | rfl
      · right
        refine ⟨i, ν + 1, 0, Nat.succ_pos ν, ?_⟩
        simp only [normalFormWord_def, deltaWord_zero, List.append_nil]
        rw [gammaWord_succ_right, cs.wordProd_append, cs.wordProd_singleton, ← s_def]
      · cases ν with
        | zero => exact absurd hν (Nat.lt_irrefl 0)
        | succ ν' =>
          cases ν' with
          | zero =>
            left
            simp [normalFormWord_def, ← s_def]
          | succ ν'' =>
            right
            refine ⟨i, ν'' + 1, 0, Nat.succ_pos _, ?_⟩
            have hlast : i + ((ν'' + 2 : ℕ) : ZMod 3) - 1 = i + ((ν'' + 1 : ℕ) : ZMod 3) := by
              push_cast; ring
            simp only [normalFormWord_def, deltaWord_zero, List.append_nil]
            rw [gammaWord_succ_right i (ν'' + 1), cs.wordProd_append,
              cs.wordProd_singleton, ← s_def, hlast, mul_s_cancel_right]
      · right
        refine ⟨i, ν, 1, hν, ?_⟩
        simp [normalFormWord_def, cs.wordProd_append, ← s_def]
    | succ μ' =>
      have hk3 : k = i + ν + 1 - μ' ∨ k = i + ν - μ' ∨ k = i + ν - (μ' + 1 : ℕ) := by
        rcases hz3 (k - (i + ν - μ')) with h | h | h
        · right; left; linear_combination h
        · left; linear_combination h
        · right; right
          have h2 : (2 : ZMod 3) = -1 := by decide
          rw [h2] at h; push_cast; linear_combination h
      rcases hk3 with rfl | rfl | rfl
      · right
        refine ⟨i, ν, μ', hν, ?_⟩
        rw [normalFormWord_def, normalFormWord_def, deltaWord_succ_right (i + ν + 1) μ',
          cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton,
          ← s_def, mul_assoc, mul_s_cancel_right]
      · right
        refine ⟨i, ν, μ' + 2, hν, ?_⟩
        have hlast : i + ν + 1 - ((μ' + 1 : ℕ) : ZMod 3) = i + ν - (μ' : ZMod 3) := by
          push_cast; ring
        rw [normalFormWord_def, normalFormWord_def, deltaWord_succ_right (i + ν + 1) (μ' + 1),
          cs.wordProd_append, cs.wordProd_append, cs.wordProd_append, cs.wordProd_singleton,
          ← s_def, hlast, mul_assoc]
      · right
        rcases Nat.even_or_odd (μ' + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · cases t with
          | zero => omega
          | succ t' =>
            have hμ : μ' + 1 = 2 * (t' + 1) := by omega
            rw [hμ]
            exact ⟨i, ν + 2, 2 * t' + 1, by omega,
              wordProd_normalFormWord_mul_even i ν t'⟩
        · have hμ : μ' + 1 = 2 * t + 1 := by omega
          rw [hμ]
          by_cases hν3 : 3 ≤ ν
          · refine ⟨i, ν - 2, 2 * (t + 1), by omega, ?_⟩
            have hstep := wordProd_normalFormWord_mul_even i (ν - 2) t
            have hνeq : ν - 2 + 2 = ν := by omega
            have hidx : i + ((ν - 2 : ℕ) : ZMod 3) - (2 * (t + 1) : ℕ) =
                i + (ν : ZMod 3) - (2 * t + 1 : ℕ) := by
              have h3 : (3 : ZMod 3) = 0 := by decide
              have hνc : ((ν - 2 : ℕ) : ZMod 3) = (ν : ZMod 3) - 2 := by
                have := congrArg (Nat.cast (R := ZMod 3)) hνeq
                push_cast at this
                linear_combination this
              rw [hνc]
              calc i + (ν - 2) - (2 * (t + 1) : ℕ)
                  = i + ν - (2 * t + 1 : ℕ) - (3 : ZMod 3) := by push_cast; ring
                _ = i + ν - (2 * t + 1 : ℕ) := by rw [h3, sub_zero]
            rw [hνeq, hidx] at hstep
            have := congrArg (· * s (i + ν - (2 * t + 1 : ℕ))) hstep
            simpa [mul_s_cancel_right] using this.symm
          · have hν12 : ν = 1 ∨ ν = 2 := by omega
            rcases hν12 with rfl | rfl
            · refine ⟨i - 1, 2, 2 * t + 1, by omega, ?_⟩
              have hstep := wordProd_normalFormWord_two_mul_odd (i - 1) t
              have hi1 : i - 1 + 1 = i := by ring
              have hi2 : i - 1 + 2 - (2 * t + 1 : ℕ) = i + (1 : ℕ) - (2 * t + 1 : ℕ) := by
                push_cast; ring
              rw [hi1, hi2] at hstep
              have := congrArg (· * s (i + (1 : ℕ) - (2 * t + 1 : ℕ))) hstep
              simpa [mul_s_cancel_right] using this.symm
            · exact ⟨i + 1, 1, 2 * t + 1, Nat.one_pos,
                wordProd_normalFormWord_two_mul_odd i t⟩

/-! ### Euclidean root system `A₂`, orthogonal and affine reflections, and `Ã₂` realization -/

/-- The 2-dimensional Euclidean plane `E = {(v₀, v₁, v₂) ∈ ℝ³ | v₀ + v₁ + v₂ = 0}`. -/
def E : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) where
  carrier := {v | v.ofLp 0 + v.ofLp 1 + v.ofLp 2 = 0}
  add_mem' := by
    intro a b ha hb
    have ha' : a.ofLp 0 + a.ofLp 1 + a.ofLp 2 = 0 := ha
    have hb' : b.ofLp 0 + b.ofLp 1 + b.ofLp 2 = 0 := hb
    change (a.ofLp 0 + b.ofLp 0) + (a.ofLp 1 + b.ofLp 1) + (a.ofLp 2 + b.ofLp 2) = 0
    linarith
  zero_mem' := by
    change (0 : ℝ) + 0 + 0 = 0
    ring
  smul_mem' := by
    intro c a ha
    have ha' : a.ofLp 0 + a.ofLp 1 + a.ofLp 2 = 0 := ha
    change c * a.ofLp 0 + c * a.ofLp 1 + c * a.ofLp 2 = 0
    have : c * a.ofLp 0 + c * a.ofLp 1 + c * a.ofLp 2 = c * (a.ofLp 0 + a.ofLp 1 + a.ofLp 2) := by
      ring
    rw [this, ha', mul_zero]

/-- Constructor for elements of `E` from three coordinates summing to zero. -/
def vecE (x y z : ℝ) (h : x + y + z = 0) : E :=
  ⟨WithLp.toLp 2 ![x, y, z], by
    change x + y + z = 0
    exact h⟩

@[simp]
theorem vecE_coord0 (x y z : ℝ) (h : x + y + z = 0) : (vecE x y z h).1.ofLp 0 = x := by rfl

@[simp]
theorem vecE_coord1 (x y z : ℝ) (h : x + y + z = 0) : (vecE x y z h).1.ofLp 1 = y := by rfl

@[simp]
theorem vecE_coord2 (x y z : ℝ) (h : x + y + z = 0) : (vecE x y z h).1.ofLp 2 = z := by rfl

theorem E_sum_coords (x : E) : x.1.ofLp 0 + x.1.ofLp 1 + x.1.ofLp 2 = 0 := x.2

theorem E_ext {x y : E} (h0 : x.1.ofLp 0 = y.1.ofLp 0) (h1 : x.1.ofLp 1 = y.1.ofLp 1)
    (h2 : x.1.ofLp 2 = y.1.ofLp 2) : x = y := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem inner_E_eq (x y : E) :
    inner ℝ x y = x.1.ofLp 0 * y.1.ofLp 0 + x.1.ofLp 1 * y.1.ofLp 1 + x.1.ofLp 2 * y.1.ofLp 2 := by
  change inner ℝ x.1 y.1 = _
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The simple root `α = (1, -1, 0) ∈ E` (corresponding to `s₂`). -/
def rootAlpha : E := vecE 1 (-1) 0 (by norm_num)

/-- The simple root `β = (0, 1, -1) ∈ E` (corresponding to `s₁`). -/
def rootBeta : E := vecE 0 1 (-1) (by norm_num)

/-- The highest root `α + β = (1, 0, -1) ∈ E`. -/
def rootAlphaBeta : E := vecE 1 0 (-1) (by norm_num)

theorem rootAlpha_add_rootBeta : rootAlpha + rootBeta = rootAlphaBeta := by
  apply E_ext <;> norm_num [rootAlpha, rootBeta, rootAlphaBeta]

/-- The `A₂` root system `Φ = {±α, ±β, ±(α + β)} ⊂ E`. -/
def rootSystemPhi : Set E :=
  {rootAlpha, -rootAlpha, rootBeta, -rootBeta, rootAlphaBeta, -rootAlphaBeta}

theorem mem_rootSystemPhi_iff {γ : E} :
    γ ∈ rootSystemPhi ↔
      γ = rootAlpha ∨ γ = -rootAlpha ∨ γ = rootBeta ∨ γ = -rootBeta ∨
        γ = rootAlphaBeta ∨ γ = -rootAlphaBeta := by rfl

theorem inner_rootAlpha (x : E) : inner ℝ x rootAlpha = x.1.ofLp 0 - x.1.ofLp 1 := by
  rw [inner_E_eq]; norm_num [rootAlpha]; ring

theorem inner_rootBeta (x : E) : inner ℝ x rootBeta = x.1.ofLp 1 - x.1.ofLp 2 := by
  rw [inner_E_eq]; norm_num [rootBeta]; ring

theorem inner_rootAlphaBeta (x : E) : inner ℝ x rootAlphaBeta = x.1.ofLp 0 - x.1.ofLp 2 := by
  rw [inner_E_eq]; norm_num [rootAlphaBeta]; ring

/-- The coroot `α^∨ = (2 / ⟨α, α⟩) α` for `α ∈ E`. -/
noncomputable def coroot (γ : E) : E :=
  (2 / inner ℝ γ γ) • γ

theorem coroot_def (γ : E) : coroot γ = (2 / inner ℝ γ γ) • γ := by rfl

@[simp]
theorem coroot_rootAlpha : coroot rootAlpha = rootAlpha := by
  rw [coroot_def, inner_rootAlpha]; norm_num [rootAlpha]

@[simp]
theorem coroot_rootBeta : coroot rootBeta = rootBeta := by
  rw [coroot_def, inner_rootBeta]; norm_num [rootBeta]

@[simp]
theorem coroot_rootAlphaBeta : coroot rootAlphaBeta = rootAlphaBeta := by
  rw [coroot_def, inner_rootAlphaBeta]; norm_num [rootAlphaBeta]

/-- The linear hyperplane `H_γ = {x ∈ E | ⟨x, γ⟩ = 0}`. -/
def linearHyperplane (γ : E) : Set E :=
  {x | inner ℝ x γ = 0}

theorem mem_linearHyperplane_iff {γ x : E} : x ∈ linearHyperplane γ ↔ inner ℝ x γ = 0 := by rfl

private theorem orthRefl_invol (γ x : E) :
    let f : E → E := fun y ↦ y - inner ℝ y γ • coroot γ
    f (f x) = x := by
  intro f
  by_cases hγ : γ = 0
  · subst hγ
    simp [f, coroot_def]
  · have hpos : inner ℝ γ γ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hγ)
    have hinner : inner ℝ (f x) γ = -inner ℝ x γ := by
      simp only [f, coroot_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      field_simp [hpos]
      ring
    simp only [f, hinner, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- The orthogonal reflection `s_γ(x) = x - ⟨x, γ⟩ γ^∨` across `H_γ`. -/
noncomputable def orthRefl (γ : E) : E ≃ₗ[ℝ] E where
  toFun x := x - inner ℝ x γ • coroot γ
  map_add' x y := by
    simp only [inner_add_left, add_smul]
    abel
  map_smul' c x := by
    simp only [inner_smul_left, RCLike.conj_to_real, smul_sub, smul_smul, RingHom.id_apply]
  invFun x := x - inner ℝ x γ • coroot γ
  left_inv := orthRefl_invol γ
  right_inv := orthRefl_invol γ

theorem orthRefl_apply (γ x : E) : orthRefl γ x = x - inner ℝ x γ • coroot γ := by rfl

/-- The finite Weyl group `A₂` generated by the orthogonal reflections `{s_α | α ∈ Φ}`. -/
noncomputable def weylGroupA2 : Subgroup (E ≃ₗ[ℝ] E) :=
  Subgroup.closure (orthRefl '' rootSystemPhi)

/-- The affine hyperplane `H_{γ, k} = {x ∈ E | ⟨x, γ⟩ = k}`. -/
def affineHyperplane (γ : E) (k : ℤ) : Set E :=
  {x | inner ℝ x γ = (k : ℝ)}

theorem mem_affineHyperplane_iff {γ x : E} {k : ℤ} :
    x ∈ affineHyperplane γ k ↔ inner ℝ x γ = (k : ℝ) := by rfl

/-- The affine reflection `s_{γ; k}(x) = x - (⟨x, γ⟩ - k) γ^∨` across `H_{γ, k}`. -/
noncomputable def affineRefl (γ : E) (k : ℤ) : E ≃ᵃ[ℝ] E :=
  (orthRefl γ).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E ((k : ℝ) • coroot γ))

theorem affineRefl_apply (γ : E) (k : ℤ) (x : E) :
    affineRefl γ k x = x - (inner ℝ x γ - (k : ℝ)) • coroot γ := by
  simp only [affineRefl, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, orthRefl_apply,
    AffineEquiv.constVAdd_apply, vadd_eq_add, sub_smul]
  abel

@[simp]
theorem affineRefl_mul_self (γ : E) (k : ℤ) : affineRefl γ k * affineRefl γ k = 1 := by
  apply AffineEquiv.ext
  intro x
  change affineRefl γ k (affineRefl γ k x) = x
  by_cases hγ : γ = 0
  · subst hγ
    simp [affineRefl_apply, coroot_def]
  · have hpos : inner ℝ γ γ ≠ 0 := ne_of_gt (real_inner_self_pos.mpr hγ)
    rw [affineRefl_apply, affineRefl_apply]
    have hinner : inner ℝ (x - (inner ℝ x γ - (k : ℝ)) • coroot γ) γ =
        2 * (k : ℝ) - inner ℝ x γ := by
      simp only [coroot_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      field_simp [hpos]
      ring
    rw [hinner]
    have hcoef : (2 * (k : ℝ) - inner ℝ x γ - (k : ℝ)) = -(inner ℝ x γ - (k : ℝ)) := by ring
    rw [hcoef, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- The affine Weyl group `Ã₂` as the subgroup of `E ≃ᵃ[ℝ] E` generated by
`{s_{α; k} | α ∈ Φ, k ∈ ℤ}`. -/
noncomputable def affineWeylGroupA2 : Subgroup (E ≃ᵃ[ℝ] E) :=
  Subgroup.closure {f | ∃ γ ∈ rootSystemPhi, ∃ k : ℤ, f = affineRefl γ k}

theorem affineRefl_mem_affineWeylGroupA2 {γ : E} (hγ : γ ∈ rootSystemPhi) (k : ℤ) :
    affineRefl γ k ∈ affineWeylGroupA2 :=
  Subgroup.subset_closure ⟨γ, hγ, k, rfl⟩

theorem affineRefl_rootAlpha_coord (k : ℤ) (x : E) :
    (affineRefl rootAlpha k x).1.ofLp 0 = x.1.ofLp 1 + (k : ℝ) ∧
    (affineRefl rootAlpha k x).1.ofLp 1 = x.1.ofLp 0 - (k : ℝ) ∧
    (affineRefl rootAlpha k x).1.ofLp 2 = x.1.ofLp 2 := by
  rw [affineRefl_apply, inner_rootAlpha, coroot_rootAlpha]
  refine ⟨?_, ?_, ?_⟩ <;> simp [rootAlpha] <;> ring

theorem affineRefl_rootBeta_coord (k : ℤ) (x : E) :
    (affineRefl rootBeta k x).1.ofLp 0 = x.1.ofLp 0 ∧
    (affineRefl rootBeta k x).1.ofLp 1 = x.1.ofLp 2 + (k : ℝ) ∧
    (affineRefl rootBeta k x).1.ofLp 2 = x.1.ofLp 1 - (k : ℝ) := by
  rw [affineRefl_apply, inner_rootBeta, coroot_rootBeta]
  refine ⟨?_, ?_, ?_⟩ <;> simp [rootBeta] <;> ring

theorem affineRefl_rootAlphaBeta_coord (k : ℤ) (x : E) :
    (affineRefl rootAlphaBeta k x).1.ofLp 0 = x.1.ofLp 2 + (k : ℝ) ∧
    (affineRefl rootAlphaBeta k x).1.ofLp 1 = x.1.ofLp 1 ∧
    (affineRefl rootAlphaBeta k x).1.ofLp 2 = x.1.ofLp 0 - (k : ℝ) := by
  rw [affineRefl_apply, inner_rootAlphaBeta, coroot_rootAlphaBeta]
  refine ⟨?_, ?_, ?_⟩ <;> simp [rootAlphaBeta] <;> ring

private theorem zmod3_cases {p : ZMod 3 → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2)
    (k : ZMod 3) : p k := by
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

private noncomputable def genAffineRefl (i : ZMod 3) : affineWeylGroupA2 :=
  if i = 0 then ⟨affineRefl rootAlphaBeta 1,
      affineRefl_mem_affineWeylGroupA2 (by simp [rootSystemPhi]) 1⟩
  else if i = 1 then ⟨affineRefl rootBeta 0,
      affineRefl_mem_affineWeylGroupA2 (by simp [rootSystemPhi]) 0⟩
  else ⟨affineRefl rootAlpha 0,
      affineRefl_mem_affineWeylGroupA2 (by simp [rootSystemPhi]) 0⟩

private theorem genAffineRefl_0 : (genAffineRefl 0).1 = affineRefl rootAlphaBeta 1 := by
  simp [genAffineRefl]

private theorem genAffineRefl_1 : (genAffineRefl 1).1 = affineRefl rootBeta 0 := by
  simp [genAffineRefl]

private theorem genAffineRefl_2 : (genAffineRefl 2).1 = affineRefl rootAlpha 0 := by
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [genAffineRefl, h20, h21]

private theorem genAffineRefl_isLiftable :
    coxeterMatrixATilde2.IsLiftable genAffineRefl := by
  intro i j
  induction i using zmod3_cases <;> induction j using zmod3_cases
  · rw [coxeterMatrixATilde2_diag, pow_one]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_one, genAffineRefl_0, affineRefl_mul_self]
  · have hM : coxeterMatrixATilde2.M 0 1 = 3 := by decide
    rw [hM, pow_three]
    apply Subtype.ext; apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [Subgroup.coe_mul, AffineEquiv.coe_mul, genAffineRefl_0, genAffineRefl_1,
        affineRefl_rootBeta_coord, affineRefl_rootAlphaBeta_coord]
  · have hM : coxeterMatrixATilde2.M 0 2 = 3 := by decide
    rw [hM, pow_three]
    apply Subtype.ext; apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [Subgroup.coe_mul, AffineEquiv.coe_mul, genAffineRefl_0, genAffineRefl_2,
        affineRefl_rootAlpha_coord, affineRefl_rootAlphaBeta_coord]
  · have hM : coxeterMatrixATilde2.M 1 0 = 3 := by decide
    rw [hM, pow_three]
    apply Subtype.ext; apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [Subgroup.coe_mul, AffineEquiv.coe_mul, genAffineRefl_0, genAffineRefl_1,
        affineRefl_rootBeta_coord, affineRefl_rootAlphaBeta_coord]
  · rw [coxeterMatrixATilde2_diag, pow_one]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_one, genAffineRefl_1, affineRefl_mul_self]
  · have hM : coxeterMatrixATilde2.M 1 2 = 3 := by decide
    rw [hM, pow_three]
    apply Subtype.ext; apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [Subgroup.coe_mul, AffineEquiv.coe_mul, genAffineRefl_1, genAffineRefl_2,
        affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord]
  · have hM : coxeterMatrixATilde2.M 2 0 = 3 := by decide
    rw [hM, pow_three]
    apply Subtype.ext; apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [Subgroup.coe_mul, AffineEquiv.coe_mul, genAffineRefl_0, genAffineRefl_2,
        affineRefl_rootAlpha_coord, affineRefl_rootAlphaBeta_coord]
  · have hM : coxeterMatrixATilde2.M 2 1 = 3 := by decide
    rw [hM, pow_three]
    apply Subtype.ext; apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [Subgroup.coe_mul, AffineEquiv.coe_mul, genAffineRefl_1, genAffineRefl_2,
        affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord]
  · rw [coxeterMatrixATilde2_diag, pow_one]
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_one, genAffineRefl_2, affineRefl_mul_self]

/-- The homomorphism `W →* affineWeylGroupA2` mapping `s₀ ↦ s_{α+β; 1}`, `s₁ ↦ s_{β; 0}`,
`s₂ ↦ s_{α; 0}`. -/
noncomputable def toAffineWeyl : W →* affineWeylGroupA2 :=
  cs.lift ⟨genAffineRefl, genAffineRefl_isLiftable⟩

@[simp]
theorem toAffineWeyl_s0 : (toAffineWeyl (s 0)).1 = affineRefl rootAlphaBeta 1 := by
  rw [toAffineWeyl, s_def, cs.lift_apply_simple]
  simp [genAffineRefl]

@[simp]
theorem toAffineWeyl_s1 : (toAffineWeyl (s 1)).1 = affineRefl rootBeta 0 := by
  rw [toAffineWeyl, s_def, cs.lift_apply_simple]
  simp [genAffineRefl]

@[simp]
theorem toAffineWeyl_s2 : (toAffineWeyl (s 2)).1 = affineRefl rootAlpha 0 := by
  rw [toAffineWeyl, s_def, cs.lift_apply_simple]
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  simp [genAffineRefl, h20, h21]

/-- The fundamental open alcove `A₀ = {x ∈ E | 0 < ⟨x, α⟩, 0 < ⟨x, β⟩, ⟨x, α + β⟩ < 1}`. -/
def fundamentalAlcove : Set E :=
  {x | 0 < inner ℝ x rootAlpha ∧ 0 < inner ℝ x rootBeta ∧ inner ℝ x rootAlphaBeta < 1}

theorem mem_fundamentalAlcove_iff {x : E} :
    x ∈ fundamentalAlcove ↔
      0 < inner ℝ x rootAlpha ∧ 0 < inner ℝ x rootBeta ∧ inner ℝ x rootAlphaBeta < 1 := by rfl

/-- The closed fundamental alcove `Ā₀ = {x ∈ E | 0 ≤ ⟨x, α⟩, 0 ≤ ⟨x, β⟩, ⟨x, α + β⟩ ≤ 1}`. -/
def closedFundamentalAlcove : Set E :=
  {x | 0 ≤ inner ℝ x rootAlpha ∧ 0 ≤ inner ℝ x rootBeta ∧ inner ℝ x rootAlphaBeta ≤ 1}

theorem mem_closedFundamentalAlcove_iff {x : E} :
    x ∈ closedFundamentalAlcove ↔
      0 ≤ inner ℝ x rootAlpha ∧ 0 ≤ inner ℝ x rootBeta ∧ inner ℝ x rootAlphaBeta ≤ 1 := by rfl

/-- The barycenter `b₀ = (1/3, 0, -1/3)` of the fundamental alcove `A₀`. -/
noncomputable def barycenter0 : E :=
  vecE (1 / 3) 0 (-1 / 3) (by norm_num)

theorem barycenter0_mem_fundamentalAlcove : barycenter0 ∈ fundamentalAlcove := by
  simp only [fundamentalAlcove, Set.mem_ofPred_eq, inner_rootAlpha, inner_rootBeta,
    inner_rootAlphaBeta, barycenter0, vecE_coord0, vecE_coord1, vecE_coord2]
  norm_num

/-- The open alcove associated to `w ∈ Ã₂`. -/
noncomputable def alcove (w : W) : Set E :=
  (toAffineWeyl w).1 '' fundamentalAlcove

theorem alcove_def (w : W) : alcove w = (toAffineWeyl w).1 '' fundamentalAlcove := by rfl

/-- The closed alcove (equilateral triangle in `E`) associated to `w ∈ Ã₂`. -/
noncomputable def closedAlcove (w : W) : Set E :=
  (toAffineWeyl w).1 '' closedFundamentalAlcove

theorem closedAlcove_def (w : W) :
    closedAlcove w = (toAffineWeyl w).1 '' closedFundamentalAlcove := by rfl

/-- The barycenter `w(b₀)` of the alcove associated to `w ∈ Ã₂`. -/
noncomputable def barycenter (w : W) : E :=
  (toAffineWeyl w).1 barycenter0

theorem barycenter_def (w : W) : barycenter w = (toAffineWeyl w).1 barycenter0 := by rfl

@[simp]
theorem barycenter_one : barycenter 1 = barycenter0 := by
  simp [barycenter_def]

theorem barycenter_mul (u v : W) : barycenter (u * v) = (toAffineWeyl u).1 (barycenter v) := by
  simp [barycenter_def, map_mul]

/-- The 120-degree rotation `R(x₀, x₁, x₂) = (x₁ + 1/3, x₂ + 1/3, x₀ - 2/3)` about `b₀`,
intertwining `shiftAut 1` on `W`. -/
private noncomputable def rot120 (x : E) : E :=
  vecE (x.1.ofLp 1 + 1 / 3) (x.1.ofLp 2 + 1 / 3) (x.1.ofLp 0 - 2 / 3) (by
    have := E_sum_coords x; linarith)

private theorem rot120_barycenter0 : rot120 barycenter0 = barycenter0 := by
  apply E_ext <;> simp [rot120, barycenter0] <;> norm_num

private theorem rot120_s (i : ZMod 3) (x : E) :
    rot120 ((toAffineWeyl (s i)).1 x) = (toAffineWeyl (s (i + 1))).1 (rot120 x) := by
  have h01 : (0 : ZMod 3) + 1 = 1 := by decide
  have h11 : (1 : ZMod 3) + 1 = 2 := by decide
  have h21 : (2 : ZMod 3) + 1 = 0 := by decide
  induction i using zmod3_cases
  · rw [h01]; apply E_ext
    · simp [rot120, toAffineWeyl_s0, toAffineWeyl_s1,
        affineRefl_rootAlphaBeta_coord, affineRefl_rootBeta_coord]
    · simp [rot120, toAffineWeyl_s0, toAffineWeyl_s1,
        affineRefl_rootAlphaBeta_coord, affineRefl_rootBeta_coord]; ring
    · simp [rot120, toAffineWeyl_s0, toAffineWeyl_s1,
        affineRefl_rootAlphaBeta_coord, affineRefl_rootBeta_coord]; ring
  · rw [h11]; apply E_ext
    · simp [rot120, toAffineWeyl_s1, toAffineWeyl_s2,
        affineRefl_rootBeta_coord, affineRefl_rootAlpha_coord]
    · simp [rot120, toAffineWeyl_s1, toAffineWeyl_s2,
        affineRefl_rootBeta_coord, affineRefl_rootAlpha_coord]
    · simp [rot120, toAffineWeyl_s1, toAffineWeyl_s2,
        affineRefl_rootBeta_coord, affineRefl_rootAlpha_coord]
  · rw [h21]; apply E_ext
    · simp [rot120, toAffineWeyl_s2, toAffineWeyl_s0,
        affineRefl_rootAlpha_coord, affineRefl_rootAlphaBeta_coord]; ring
    · simp [rot120, toAffineWeyl_s2, toAffineWeyl_s0,
        affineRefl_rootAlpha_coord, affineRefl_rootAlphaBeta_coord]
    · simp [rot120, toAffineWeyl_s2, toAffineWeyl_s0,
        affineRefl_rootAlpha_coord, affineRefl_rootAlphaBeta_coord]; ring

private theorem barycenter_shiftAut_one (w : W) :
    barycenter (shiftAut 1 w) = rot120 (barycenter w) := by
  refine cs.simple_induction_left (p := fun x ↦ barycenter (shiftAut 1 x) = rot120 (barycenter x))
    w ?_ ?_
  · simp [rot120_barycenter0]
  · intro x i ih
    change barycenter (shiftAut 1 (s i * x)) = rot120 (barycenter (s i * x))
    rw [map_mul, shiftAut_simple, barycenter_mul, barycenter_mul, ih, rot120_s]

private theorem zmod3_arith :
    ((0 : ZMod 3) + 1 = 1) ∧ ((1 : ZMod 3) + 1 = 2) ∧ ((2 : ZMod 3) + 1 = 0) ∧
    ((0 : ZMod 3) - 1 = 2) ∧ ((1 : ZMod 3) - 1 = 0) ∧ ((2 : ZMod 3) - 1 = 1) ∧
    ((3 : ZMod 3) = 0) ∧ ((4 : ZMod 3) = 1) ∧ ((5 : ZMod 3) = 2) := by decide

private theorem barycenter_gamma0_step6 (w : W) :
    (barycenter (cs.wordProd (gammaWord 0 6) * w)).1.ofLp 0 = (barycenter w).1.ofLp 0 + 2 ∧
    (barycenter (cs.wordProd (gammaWord 0 6) * w)).1.ofLp 1 = (barycenter w).1.ofLp 1 - 1 ∧
    (barycenter (cs.wordProd (gammaWord 0 6) * w)).1.ofLp 2 = (barycenter w).1.ofLp 2 - 1 := by
  have hg6 : gammaWord 0 6 = [0, 1, 2, 0, 1, 2] := by decide
  rw [hg6]
  simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, mul_assoc, barycenter_mul,
    toAffineWeyl_s0, toAffineWeyl_s1, toAffineWeyl_s2, affineRefl_rootAlpha_coord,
    affineRefl_rootBeta_coord, affineRefl_rootAlphaBeta_coord]
  refine ⟨by ring, by ring, by ring⟩

/-- Exact Euclidean inner products of `barycenter (normalFormWord 0 ν μ)` with `α + β` and `β`. -/
theorem inner_barycenter_normalFormWord_zero (ν μ : ℕ) :
    (Even ν →
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlphaBeta =
        (ν : ℝ) / 2 + (if Even μ then 2 / 3 else 1 / 3) ∧
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootBeta =
        -((μ : ℝ) + (if Even μ then 0 else 1)) / 2 + (if Even μ then 1 / 3 else 2 / 3)) ∧
    (Odd ν →
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlphaBeta =
        ((ν + μ + 1 : ℕ) - (if Even μ then (0 : ℝ) else 1)) / 2 +
          (if Even μ then 1 / 3 else 2 / 3) ∧
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootBeta =
        ((μ + 1 : ℕ) - (if Even μ then (1 : ℝ) else 0)) / 2 +
          (if Even μ then 2 / 3 else 1 / 3)) := by
  have hν_step : ∀ (ν' μ' : ℕ),
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 (ν' + 6) μ'))) rootAlphaBeta =
        inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν' μ'))) rootAlphaBeta + 3 ∧
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 (ν' + 6) μ'))) rootBeta =
        inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν' μ'))) rootBeta := by
    intro ν' μ'
    have hnf : normalFormWord 0 (ν' + 6) μ' = gammaWord 0 6 ++ normalFormWord 0 ν' μ' := by
      rw [normalFormWord_def, normalFormWord_def, Nat.add_comm ν' 6, gammaWord_add 0 6 ν',
        List.append_assoc]
      have h6 : (6 : ZMod 3) = 0 := by decide
      have harg : (0 : ZMod 3) + ((6 + ν' : ℕ) : ZMod 3) + 1 = 0 + (ν' : ZMod 3) + 1 := by
        push_cast; rw [h6]; ring
      rw [harg]
      simp [h6]
    rw [hnf, cs.wordProd_append, inner_rootAlphaBeta, inner_rootBeta, inner_rootAlphaBeta,
      inner_rootBeta]
    have h6 := barycenter_gamma0_step6 (cs.wordProd (normalFormWord 0 ν' μ'))
    exact ⟨by linarith, by linarith⟩
  have hμ_step : ∀ (ν' μ' : ℕ),
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν' (μ' + 6)))) rootAlphaBeta =
        inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν' μ'))) rootAlphaBeta +
          (if Even ν' then 0 else 3) ∧
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν' (μ' + 6)))) rootBeta =
        inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν' μ'))) rootBeta +
          (if Even ν' then -3 else 3) := by
    intro ν' μ'
    induction ν' using Nat.strong_induction_on generalizing μ' with
    | ind ν' ihν =>
      by_cases h6 : 6 ≤ ν'
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h6
        have hs1 := hν_step k (μ' + 6)
        have hs2 := hν_step k μ'
        have ih := ihν k (by omega) μ'
        have hev : Even (k + 6) ↔ Even k := by
          simp [Nat.even_add, show Even (6 : ℕ) from ⟨3, rfl⟩]
        simp only [hev] at ih ⊢
        exact ⟨by linarith, by linarith⟩
      · have hnf : normalFormWord 0 ν' (μ' + 6) =
            gammaWord 0 ν' ++ deltaWord (0 + ν' + 1) 6 ++ deltaWord (0 + ν' + 1) μ' := by
          rw [normalFormWord_def, Nat.add_comm μ' 6, deltaWord_add, ← List.append_assoc]
          have h6 : (6 : ZMod 3) = 0 := by decide
          simp [h6]
        have hact : ∀ (x : E),
            inner ℝ ((toAffineWeyl (cs.wordProd (gammaWord 0 ν') *
              cs.wordProd (deltaWord (0 + ν' + 1) 6) *
              (cs.wordProd (gammaWord 0 ν'))⁻¹)).1 x) rootAlphaBeta =
              inner ℝ x rootAlphaBeta + (if Even ν' then 0 else 3) ∧
            inner ℝ ((toAffineWeyl (cs.wordProd (gammaWord 0 ν') *
              cs.wordProd (deltaWord (0 + ν' + 1) 6) *
              (cs.wordProd (gammaWord 0 ν'))⁻¹)).1 x) rootBeta =
              inner ℝ x rootBeta + (if Even ν' then -3 else 3) := by
          intro x
          have hlt : ν' < 6 := by omega
          have h1 : gammaWord 0 1 = [0] ∧ deltaWord (0 + (1 : ℕ) + 1) 6 = [2, 1, 0, 2, 1, 0] := by
            decide
          have h2 : gammaWord 0 2 = [0, 1] ∧
              deltaWord (0 + (2 : ℕ) + 1) 6 = [0, 2, 1, 0, 2, 1] := by decide
          have h3 : gammaWord 0 3 = [0, 1, 2] ∧
              deltaWord (0 + (3 : ℕ) + 1) 6 = [1, 0, 2, 1, 0, 2] := by decide
          have h4 : gammaWord 0 4 = [0, 1, 2, 0] ∧
              deltaWord (0 + (4 : ℕ) + 1) 6 = [2, 1, 0, 2, 1, 0] := by decide
          have h5 : gammaWord 0 5 = [0, 1, 2, 0, 1] ∧
              deltaWord (0 + (5 : ℕ) + 1) 6 = [0, 2, 1, 0, 2, 1] := by decide
          interval_cases ν'
          · rw [gammaWord_zero, cs.wordProd_nil, one_mul, inv_one, mul_one]
            have hd : deltaWord (0 + (0 : ℕ) + 1) 6 = [1, 0, 2, 1, 0, 2] := by decide
            rw [hd]
            simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, map_mul,
              Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, toAffineWeyl_s0,
              toAffineWeyl_s1, toAffineWeyl_s2, inner_rootAlphaBeta, inner_rootBeta,
              affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord,
              affineRefl_rootAlphaBeta_coord, show Even (0 : ℕ) by decide, ↓reduceIte]
            exact ⟨by ring, by ring⟩
          · rw [h1.1, h1.2]
            simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, inv_s,
              map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, toAffineWeyl_s0,
              toAffineWeyl_s1, toAffineWeyl_s2, inner_rootAlphaBeta, inner_rootBeta,
              affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord,
              affineRefl_rootAlphaBeta_coord, show ¬Even (1 : ℕ) by decide, ↓reduceIte]
            exact ⟨by ring, by ring⟩
          · rw [h2.1, h2.2]
            simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, mul_inv_rev, inv_s,
              map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, toAffineWeyl_s0,
              toAffineWeyl_s1, toAffineWeyl_s2, inner_rootAlphaBeta, inner_rootBeta,
              affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord,
              affineRefl_rootAlphaBeta_coord, show Even (2 : ℕ) by decide, ↓reduceIte]
            exact ⟨by ring, by ring⟩
          · rw [h3.1, h3.2]
            simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, mul_inv_rev, inv_s,
              map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, toAffineWeyl_s0,
              toAffineWeyl_s1, toAffineWeyl_s2, inner_rootAlphaBeta, inner_rootBeta,
              affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord,
              affineRefl_rootAlphaBeta_coord, show ¬Even (3 : ℕ) by decide, ↓reduceIte]
            exact ⟨by ring, by ring⟩
          · rw [h4.1, h4.2]
            simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, mul_inv_rev, inv_s,
              map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, toAffineWeyl_s0,
              toAffineWeyl_s1, toAffineWeyl_s2, inner_rootAlphaBeta, inner_rootBeta,
              affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord,
              affineRefl_rootAlphaBeta_coord, show Even (4 : ℕ) by decide, ↓reduceIte]
            exact ⟨by ring, by ring⟩
          · rw [h5.1, h5.2]
            simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← s_def, mul_inv_rev, inv_s,
              map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, toAffineWeyl_s0,
              toAffineWeyl_s1, toAffineWeyl_s2, inner_rootAlphaBeta, inner_rootBeta,
              affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord,
              affineRefl_rootAlphaBeta_coord, show ¬Even (5 : ℕ) by decide, ↓reduceIte]
            exact ⟨by ring, by ring⟩
        have heq : cs.wordProd (normalFormWord 0 ν' (μ' + 6)) =
            (cs.wordProd (gammaWord 0 ν') * cs.wordProd (deltaWord (0 + ν' + 1) 6) *
              (cs.wordProd (gammaWord 0 ν'))⁻¹) * cs.wordProd (normalFormWord 0 ν' μ') := by
          rw [hnf, cs.wordProd_append, cs.wordProd_append, normalFormWord_def, cs.wordProd_append]
          simp [mul_assoc]
        rw [heq, barycenter_mul]
        exact hact (barycenter (cs.wordProd (normalFormWord 0 ν' μ')))
  let stepTriple : ZMod 3 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun k p ↦
    if k = 0 then (p.2.2 + 1, p.2.1, p.1 - 1)
    else if k = 1 then (p.1, p.2.2, p.2.1)
    else (p.2.1, p.1, p.2.2)
  have hs0 : ∀ p, stepTriple 0 p = (p.2.2 + 1, p.2.1, p.1 - 1) := fun p ↦ by simp [stepTriple]
  have hs1 : ∀ p, stepTriple 1 p = (p.1, p.2.2, p.2.1) := fun p ↦ by
    have h10 : (1 : ZMod 3) ≠ 0 := by decide
    simp [stepTriple, h10]
  have hs2 : ∀ p, stepTriple 2 p = (p.2.1, p.1, p.2.2) := fun p ↦ by
    have h20 : (2 : ZMod 3) ≠ 0 := by decide
    have h21 : (2 : ZMod 3) ≠ 1 := by decide
    simp [stepTriple, h20, h21]
  have hstepTriple : ∀ (k : ZMod 3) (w : W),
      ((barycenter (s k * w)).1.ofLp 0, (barycenter (s k * w)).1.ofLp 1,
        (barycenter (s k * w)).1.ofLp 2) =
      stepTriple k ((barycenter w).1.ofLp 0, (barycenter w).1.ofLp 1, (barycenter w).1.ofLp 2) := by
    intro k w
    induction k using zmod3_cases
    · rw [hs0, barycenter_mul, toAffineWeyl_s0]
      simp [affineRefl_rootAlphaBeta_coord]
    · rw [hs1, barycenter_mul, toAffineWeyl_s1]
      simp [affineRefl_rootBeta_coord]
    · rw [hs2, barycenter_mul, toAffineWeyl_s2]
      simp [affineRefl_rootAlpha_coord]
  have hwordTriple : ∀ (ω : List (ZMod 3)),
      ((barycenter (cs.wordProd ω)).1.ofLp 0, (barycenter (cs.wordProd ω)).1.ofLp 1,
        (barycenter (cs.wordProd ω)).1.ofLp 2) =
      ω.foldr stepTriple (1 / 3, 0, -1 / 3) := by
    intro ω
    induction ω with
    | nil =>
      simp [cs.wordProd_nil, barycenter_one, barycenter0]
    | cons k t ih =>
      rw [cs.wordProd_cons, ← s_def, hstepTriple, ih, List.foldr_cons]
  have hinner_triple : ∀ (ω : List (ZMod 3)),
      inner ℝ (barycenter (cs.wordProd ω)) rootAlphaBeta =
        (ω.foldr stepTriple (1 / 3, 0, -1 / 3)).1 -
        (ω.foldr stepTriple (1 / 3, 0, -1 / 3)).2.2 ∧
      inner ℝ (barycenter (cs.wordProd ω)) rootBeta =
        (ω.foldr stepTriple (1 / 3, 0, -1 / 3)).2.1 -
        (ω.foldr stepTriple (1 / 3, 0, -1 / 3)).2.2 := by
    intro ω
    have h := hwordTriple ω
    have h0 : (barycenter (cs.wordProd ω)).1.ofLp 0 = _ := congrArg Prod.fst h
    have h1 : (barycenter (cs.wordProd ω)).1.ofLp 1 = _ := congrArg (fun p ↦ p.2.1) h
    have h2 : (barycenter (cs.wordProd ω)).1.ofLp 2 = _ := congrArg (fun p ↦ p.2.2) h
    rw [inner_rootAlphaBeta, inner_rootBeta, h0, h1, h2]
    exact ⟨rfl, rfl⟩
  induction ν using Nat.strong_induction_on generalizing μ with
  | ind ν ihν =>
    by_cases hν6 : 6 ≤ ν
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hν6
      have hs := hν_step k μ
      have ih := ihν k (by omega) μ
      have hev6 : Even (k + 6) ↔ Even k := by
        simp [Nat.even_add, show Even (6 : ℕ) from ⟨3, rfl⟩]
      have hodd6 : Odd (k + 6) ↔ Odd k := by
        simp [Nat.odd_add, show Even (6 : ℕ) from ⟨3, rfl⟩]
      constructor
      · intro hev
        have hk : Even k := hev6.mp hev
        have ⟨h1, h2⟩ := ih.1 hk
        refine ⟨?_, by linarith⟩
        rw [hs.1, h1]; push_cast; ring
      · intro hodd
        have hk : Odd k := hodd6.mp hodd
        have ⟨h1, h2⟩ := ih.2 hk
        refine ⟨?_, by linarith⟩
        rw [hs.1, h1]; push_cast; ring
    · induction μ using Nat.strong_induction_on with
      | ind μ ihμ =>
        by_cases hμ6 : 6 ≤ μ
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hμ6
          have hs := hμ_step ν m
          have ih := ihμ m (by omega)
          have hevm : Even (m + 6) ↔ Even m := by
            simp [Nat.even_add, show Even (6 : ℕ) from ⟨3, rfl⟩]
          constructor
          · intro hev
            have ⟨h1, h2⟩ := ih.1 hev
            simp only [hev, ↓reduceIte] at hs
            simp only [hevm]
            refine ⟨by linarith, ?_⟩
            rw [hs.2, h2]; push_cast; ring
          · intro hodd
            have hnev : ¬Even ν := Nat.not_even_iff_odd.mpr hodd
            have ⟨h1, h2⟩ := ih.2 hodd
            simp only [hnev, ↓reduceIte] at hs
            simp only [hevm]
            refine ⟨?_, ?_⟩
            · rw [hs.1, h1]; push_cast; ring
            · rw [hs.2, h2]; push_cast; ring
        · have hinner_ab : ∀ ω, inner ℝ (barycenter (cs.wordProd ω)) rootAlphaBeta =
              (ω.foldr stepTriple (1 / 3, 0, -1 / 3)).1 -
              (ω.foldr stepTriple (1 / 3, 0, -1 / 3)).2.2 := fun ω ↦ (hinner_triple ω).1
          have hinner_b : ∀ ω, inner ℝ (barycenter (cs.wordProd ω)) rootBeta =
              (ω.foldr stepTriple (1 / 3, 0, -1 / 3)).2.1 -
              (ω.foldr stepTriple (1 / 3, 0, -1 / 3)).2.2 := fun ω ↦ (hinner_triple ω).2
          interval_cases ν <;> interval_cases μ <;>
            constructor <;> intro hpar <;>
            (try (exfalso; simp only [Nat.even_iff, Nat.odd_iff] at hpar; omega)) <;>
            simp only [hinner_ab, hinner_b, normalFormWord_def,
              gammaWord_succ, gammaWord_zero, deltaWord_succ, deltaWord_zero,
              List.nil_append, List.cons_append, List.append_nil, List.foldr_cons, List.foldr_nil,
              Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add, add_zero, sub_zero,
              zmod3_arith.1, zmod3_arith.2.1, zmod3_arith.2.2.1, zmod3_arith.2.2.2.1,
              zmod3_arith.2.2.2.2.1, zmod3_arith.2.2.2.2.2.1, zmod3_arith.2.2.2.2.2.2.1,
              zmod3_arith.2.2.2.2.2.2.2.1, zmod3_arith.2.2.2.2.2.2.2.2,
              hs0, hs1, hs2, Nat.even_iff] <;>
            norm_num

private theorem barycenter_normalFormWord_zero_sector {ν μ : ℕ} (hν : 0 < ν) :
    0 < inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlpha ∧
    1 < inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlphaBeta := by
  have hsum : inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlpha +
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootBeta =
      inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlphaBeta := by
    simp only [inner_rootAlpha, inner_rootBeta, inner_rootAlphaBeta]; ring
  have hμ0 : (0 : ℝ) ≤ μ := Nat.cast_nonneg μ
  rcases Nat.even_or_odd ν with hev | hodd
  · have hν2 : (2 : ℝ) ≤ ν := by
      have : 2 ≤ ν := by rcases hev with ⟨k, rfl⟩; omega
      exact_mod_cast this
    have ⟨h1, h2⟩ := (inner_barycenter_normalFormWord_zero ν μ).1 hev
    split_ifs at h1 h2 <;> exact ⟨by linarith, by linarith⟩
  · have hν1 : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    have ⟨h1, h2⟩ := (inner_barycenter_normalFormWord_zero ν μ).2 hodd
    split_ifs at h1 h2 <;>
      · push_cast at h1 h2
        exact ⟨by linarith, by linarith⟩

private theorem barycenter_normalFormWord_ne_barycenter0 (i : ZMod 3) {ν μ : ℕ} (hν : 0 < ν) :
    barycenter (cs.wordProd (normalFormWord i ν μ)) ≠ barycenter0 := by
  have hshift : cs.wordProd (normalFormWord i ν μ) =
      shiftAut i (cs.wordProd (normalFormWord 0 ν μ)) := by
    rw [shiftAut_wordProd, normalFormWord_def, normalFormWord_def, List.map_append,
      map_add_gammaWord, map_add_deltaWord]
    congr 2 <;> ring_nf
  rw [hshift]
  have h0 := barycenter_normalFormWord_zero_sector (μ := μ) hν
  have hi : i = 0 ∨ i = 1 ∨ i = 2 :=
    zmod3_cases (p := fun k ↦ k = 0 ∨ k = 1 ∨ k = 2)
      (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) i
  rcases hi with rfl | rfl | rfl
  · intro heq
    have hid : shiftAut 0 (cs.wordProd (normalFormWord 0 ν μ)) =
        cs.wordProd (normalFormWord 0 ν μ) := by
      have h : (shiftAut 0 : W →* W) = MonoidHom.id W := by
        apply cs.ext_simple; intro k; simp [← s_def]
      exact DFunLike.congr_fun h _
    rw [hid] at heq
    have hv := congrArg (fun x ↦ inner ℝ x rootAlphaBeta) heq
    simp only [inner_rootAlphaBeta, barycenter0, vecE_coord0, vecE_coord2] at hv
    have h0' : inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlphaBeta =
        (barycenter (cs.wordProd (normalFormWord 0 ν μ))).1.ofLp 0 -
          (barycenter (cs.wordProd (normalFormWord 0 ν μ))).1.ofLp 2 := inner_rootAlphaBeta _
    linarith [h0.2]
  · intro heq
    rw [barycenter_shiftAut_one] at heq
    have hv := congrArg (fun x ↦ inner ℝ x rootBeta) heq
    simp only [rot120, inner_rootBeta, barycenter0, vecE_coord1, vecE_coord2] at hv
    have h0' : inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlphaBeta =
        (barycenter (cs.wordProd (normalFormWord 0 ν μ))).1.ofLp 0 -
          (barycenter (cs.wordProd (normalFormWord 0 ν μ))).1.ofLp 2 := inner_rootAlphaBeta _
    linarith [h0.2]
  · intro heq
    have h2 : shiftAut 2 (cs.wordProd (normalFormWord 0 ν μ)) =
        shiftAut 1 (shiftAut 1 (cs.wordProd (normalFormWord 0 ν μ))) := by
      have hcomp : (shiftAut 2 : W →* W) = (shiftAut 1 : W →* W).comp (shiftAut 1 : W →* W) := by
        apply cs.ext_simple; intro k
        have h11 : (1 : ZMod 3) + 1 = 2 := by decide
        simp [← s_def, add_assoc, h11]
      exact DFunLike.congr_fun hcomp _
    rw [h2, barycenter_shiftAut_one, barycenter_shiftAut_one] at heq
    have hv := congrArg (fun x ↦ inner ℝ x rootAlpha) heq
    simp only [rot120, inner_rootAlpha, barycenter0, vecE_coord0, vecE_coord1, vecE_coord2] at hv
    have h0' : inner ℝ (barycenter (cs.wordProd (normalFormWord 0 ν μ))) rootAlphaBeta =
        (barycenter (cs.wordProd (normalFormWord 0 ν μ))).1.ofLp 0 -
          (barycenter (cs.wordProd (normalFormWord 0 ν μ))).1.ofLp 2 := inner_rootAlphaBeta _
    linarith [h0.2]

/-- `toAffineWeyl` is injective: `W` embeds faithfully into `affineWeylGroupA2`. -/
theorem toAffineWeyl_injective : Function.Injective toAffineWeyl := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨i, ν, μ, hν, rfl⟩ := exists_normalFormWord w hne
  have hb : barycenter (cs.wordProd (normalFormWord i ν μ)) = barycenter0 := by
    rw [barycenter_def, hw]; rfl
  exact barycenter_normalFormWord_ne_barycenter0 i hν hb

private theorem affineRefl_neg (γ : E) (k : ℤ) :
    affineRefl (-γ) k = affineRefl γ (-k) := by
  apply AffineEquiv.ext
  intro x
  simp only [affineRefl_apply, coroot_def, inner_neg_right, inner_neg_left, neg_neg, smul_neg,
    Int.cast_neg]
  module

private theorem affineRefl_one_mul_zero (γ : E) :
    affineRefl γ 1 * affineRefl γ 0 = AffineEquiv.constVAdd ℝ E (coroot γ) := by
  apply AffineEquiv.ext
  intro x
  change affineRefl γ 1 (affineRefl γ 0 x) = coroot γ + x
  have h0 : affineRefl γ 0 = (orthRefl γ).toAffineEquiv := by
    apply AffineEquiv.ext; intro y; simp [affineRefl_apply, orthRefl_apply]
  have h1 : affineRefl γ 1 =
      (orthRefl γ).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E (coroot γ)) := by
    apply AffineEquiv.ext; intro y
    simp only [affineRefl_apply, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv,
      orthRefl_apply, AffineEquiv.constVAdd_apply, vadd_eq_add, Int.cast_one, sub_smul, one_smul]
    abel
  rw [h0, h1]
  simp only [AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, AffineEquiv.constVAdd_apply,
    vadd_eq_add]
  have hinv : orthRefl γ (orthRefl γ x) = x := orthRefl_invol γ x
  rw [hinv]

private theorem zpow_constVAdd (v : E) (k : ℤ) (x : E) :
    ((AffineEquiv.constVAdd ℝ E v) ^ k) x = (k : ℝ) • v + x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_add, zpow_one, AffineEquiv.coe_mul, Function.comp_apply,
      AffineEquiv.constVAdd_apply, vadd_eq_add, ih]
    push_cast
    module
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-n : ℤ) (-1), zpow_add, zpow_neg_one, AffineEquiv.coe_mul,
      Function.comp_apply]
    have hinv : ((AffineEquiv.constVAdd ℝ E v)⁻¹) ((AffineEquiv.constVAdd ℝ E v ^ (-n : ℤ)) x) =
        -v + (AffineEquiv.constVAdd ℝ E v ^ (-n : ℤ)) x := by
      apply (AffineEquiv.constVAdd ℝ E v).injective
      change v + _ = v + (-v + _)
      have hc : (AffineEquiv.constVAdd ℝ E v)
          ((AffineEquiv.constVAdd ℝ E v)⁻¹ ((AffineEquiv.constVAdd ℝ E v ^ (-n : ℤ)) x)) =
          (AffineEquiv.constVAdd ℝ E v ^ (-n : ℤ)) x :=
        AffineEquiv.apply_symm_apply _ _
      simp only [AffineEquiv.constVAdd_apply, vadd_eq_add] at hc
      rw [hc]
      abel
    rw [hinv, ih]
    push_cast
    module


private theorem affineRefl_eq_zpow_mul_zero (γ : E) (k : ℤ) :
    affineRefl γ k = (affineRefl γ 1 * affineRefl γ 0) ^ k * affineRefl γ 0 := by
  apply AffineEquiv.ext
  intro x
  rw [affineRefl_one_mul_zero, AffineEquiv.coe_mul, Function.comp_apply, zpow_constVAdd]
  simp only [affineRefl_apply, Int.cast_zero, sub_zero, sub_smul]
  abel

/-- Every affine reflection `s_{γ; k}` with `γ ∈ Φ` and `k ∈ ℤ` lies in the range of
`toAffineWeyl`, so `toAffineWeyl` is surjective. -/
theorem toAffineWeyl_surjective : Function.Surjective toAffineWeyl := by
  have hα0 : affineRefl rootAlpha 0 ∈ (toAffineWeyl.range.map affineWeylGroupA2.subtype) :=
    ⟨_, ⟨s 2, rfl⟩, toAffineWeyl_s2⟩
  have hβ0 : affineRefl rootBeta 0 ∈ (toAffineWeyl.range.map affineWeylGroupA2.subtype) :=
    ⟨_, ⟨s 1, rfl⟩, toAffineWeyl_s1⟩
  have hαβ1 : affineRefl rootAlphaBeta 1 ∈ (toAffineWeyl.range.map affineWeylGroupA2.subtype) :=
    ⟨_, ⟨s 0, rfl⟩, toAffineWeyl_s0⟩
  have hαβ0 : affineRefl rootAlphaBeta 0 ∈ (toAffineWeyl.range.map affineWeylGroupA2.subtype) := by
    refine ⟨toAffineWeyl (s 1 * s 2 * s 1), ⟨s 1 * s 2 * s 1, rfl⟩, ?_⟩
    apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [map_mul, toAffineWeyl_s1, toAffineWeyl_s2, AffineEquiv.coe_mul,
        affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord, affineRefl_rootAlphaBeta_coord]
  have hα1 : affineRefl rootAlpha 1 ∈ (toAffineWeyl.range.map affineWeylGroupA2.subtype) := by
    refine ⟨toAffineWeyl (s 1 * s 0 * s 1), ⟨s 1 * s 0 * s 1, rfl⟩, ?_⟩
    apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [map_mul, toAffineWeyl_s0, toAffineWeyl_s1, AffineEquiv.coe_mul,
        affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord, affineRefl_rootAlphaBeta_coord]
  have hβ1 : affineRefl rootBeta 1 ∈ (toAffineWeyl.range.map affineWeylGroupA2.subtype) := by
    refine ⟨toAffineWeyl (s 2 * s 0 * s 2), ⟨s 2 * s 0 * s 2, rfl⟩, ?_⟩
    apply AffineEquiv.ext; intro x; apply E_ext <;>
      simp [map_mul, toAffineWeyl_s0, toAffineWeyl_s2, AffineEquiv.coe_mul,
        affineRefl_rootAlpha_coord, affineRefl_rootBeta_coord, affineRefl_rootAlphaBeta_coord]
  let R : Subgroup (E ≃ᵃ[ℝ] E) := toAffineWeyl.range.map affineWeylGroupA2.subtype
  have hgen : ∀ γ, affineRefl γ 0 ∈ R → affineRefl γ 1 ∈ R → ∀ k : ℤ, affineRefl γ k ∈ R := by
    intro γ h0 h1 k
    rw [affineRefl_eq_zpow_mul_zero]
    exact R.mul_mem (R.zpow_mem (R.mul_mem h1 h0) k) h0
  have hle : affineWeylGroupA2 ≤ R := by
    rw [affineWeylGroupA2, Subgroup.closure_le]
    rintro _ ⟨γ, hγ, k, rfl⟩
    rcases hγ with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hgen rootAlpha hα0 hα1 k
    · rw [affineRefl_neg]; exact hgen rootAlpha hα0 hα1 (-k)
    · exact hgen rootBeta hβ0 hβ1 k
    · rw [affineRefl_neg]; exact hgen rootBeta hβ0 hβ1 (-k)
    · exact hgen rootAlphaBeta hαβ0 hαβ1 k
    · rw [affineRefl_neg]; exact hgen rootAlphaBeta hαβ0 hαβ1 (-k)
  intro y
  have hy : y.1 ∈ R := hle y.2
  rcases hy with ⟨z, ⟨w, rfl⟩, hzy⟩
  exact ⟨w, Subtype.ext hzy⟩

/-- Explicit group isomorphism between the abstract Coxeter group `W` of type `Ã₂` and the
Euclidean affine Weyl group `affineWeylGroupA2` on `E ⊂ ℝ³`. -/
noncomputable def coxeterEquivAffineWeyl : W ≃* affineWeylGroupA2 :=
  MulEquiv.ofBijective toAffineWeyl ⟨toAffineWeyl_injective, toAffineWeyl_surjective⟩

/-- Two elements of `Ã₂` have the same barycenter if and only if they are equal. -/
theorem barycenter_injective : Function.Injective barycenter := by
  intro u v huv
  have h1 : barycenter (u⁻¹ * v) = barycenter0 := by
    rw [barycenter_mul, ← huv, ← barycenter_mul, inv_mul_cancel, barycenter_one]
  have heq1 : u⁻¹ * v = 1 := by
    by_contra hne
    obtain ⟨i, ν, μ, hν, hnf⟩ := exists_normalFormWord (u⁻¹ * v) hne
    rw [hnf] at h1
    exact barycenter_normalFormWord_ne_barycenter0 i hν h1
  exact inv_mul_eq_one.mp heq1

/-! ### Specialization of combinatorial galleries and trivial shadows to `Ã₂` -/

/-- The trivial shadow `Sh(w)` of `w ∈ Ã₂`. -/
def Sh (w : W) : Set W :=
  cs.trivialShadow w

theorem Sh_def (w : W) : Sh w = cs.trivialShadow w := by rfl

theorem mem_Sh_iff_bruhatLE {w x : W} : x ∈ Sh w ↔ cs.BruhatLE x w :=
  cs.mem_trivialShadow_iff_bruhatLE

theorem Sh_mul_simple {w : W} {i : ZMod 3} (h : ¬cs.IsRightDescent w i) :
    Sh (w * s i) = Sh w ∪ (· * s i) '' Sh w :=
  cs.trivialShadow_mul_simple h

theorem s_mul_mem_Sh_iff {w x : W} {i : ZMod 3} (h : cs.IsLeftDescent w i) :
    s i * x ∈ Sh w ↔ x ∈ Sh w :=
  cs.simple_mul_mem_trivialShadow_iff h

end Papers.arxiv_2607_21054
