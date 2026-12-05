module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05565.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Component Lattice Potential Boussinesq System and 3D Consistency

Formalization of Section 3.1 (Lax pair, three-component system `\eqref{eq:3csyst}`, evolutionary
form Lemma 3.2, Proposition 3.1 3D consistency, and `(3.12)`/`(3.13)` errata) of
Sun–Zhang–Nijhoff (`arXiv:2601.05565v1`) over an arbitrary field `K`. Remark 3.3 and Lemma 3.4
(`\eqref{eq:dBSQ}`) live in `Papers/arxiv_2601_05565/LpBSQNinePoint.lean`.

## Main declarations

* `bsqLaxMat`, `bsqLaxU`, `bsqLaxV`, `bsqLaxW`: `3 × 3` Lax matrices for the three-component
  lpBSQ system, their determinants `p^3 - α^3`, `p^3 - β^3`, `p^3 - γ^3`, fundamental solution
  determinant normalization `bsqLax_det_normalization`, and zero-curvature compatibility iff
  theorems (`bsqLax_compatibility_iff`, `bsqLax_compatibility_nl_iff`,
  `bsqLax_compatibility_ml_iff`).
* `LpBSQ3CompOn`, `LpBSQ3Comp2D`, `LpBSQ3Comp3D`: three-component lpBSQ system on 2D and 3D
  integer lattices.
* `LpBSQ3CompEv2D`, `LpBSQ3CompEvNM`, `LpBSQ3CompEv`, `lpBSQ3CompStep`: evolutionary form and
  repaired square update map (`+ kht`), together with characteristic-line equivalence theorems
  `lpBSQ3Comp2D_iff_exists_ev`, `lpBSQ3Comp2D_iff_exists_diagFun`,
  `lpBSQ3CompOn_nm_iff_exists_ev`, `lpBSQ3Comp3D_iff_exists_ev`, and
  `lpBSQ3Comp3D_iff_exists_diagFun`.
* `literal_3_12_counterexample`, `literal_3_13_counterexample`,
  `literal_3_13_nonconst_counterexample`: concrete rational solutions witnessing the sign and
  shift discrepancies in literal `(3.12)` and `(3.13)`.
* `cubePathN`, `cubePathM`, `cubePathL`, `bsq3Comp_cube_consistency`,
  `bsq3Comp_cube_nonvacuous`, `bsq3Comp_cube_all_faces`: 3D consistency around an elementary cube
  for the three-component lpBSQ system (`Proposition 3.1`).

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Eq. `\eqref{eq:laxUV}`–`\eqref{eq:bsqn}` (Section 3.1): `bsqLaxU`, `bsqLaxV`, `bsqLaxW`,
    `bsqLax_det_normalization`, `bsqLax_compatibility_iff`
  - Eq. `\eqref{eq:3csyst}` (Section 3.1): `LpBSQ3Comp2D`, `LpBSQ3Comp3D`
  - Proposition 3.1 (Section 3.1): `bsq3Comp_cube_consistency`, `bsq3Comp_cube_nonvacuous`,
    `bsq3Comp_cube_all_faces`
  - Lemma 3.2 & Eqs. `\eqref{eq:3csystev}`, `\eqref{eq:thbwxy}` (Section 3.1):
    `LpBSQ3CompEv`, `lpBSQ3CompStep`, `lpBSQ3Comp3D_iff_exists_ev`,
    `lpBSQ3Comp2D_iff_exists_ev`

## Formalization Notes

* `main.tex:695–697` (Eq. `(3.12)`): writing `w \wt{w} - x - \wt{y} = \kappa_1`,
  `w \wh{w} - x - \wh{y} = \kappa_2` and setting `\kappa_1 = \kappa_2 = \kappa` omits the minus
  sign and `~` shift required by `(3.9a)` (`w \wt{w} - x - \wt{y} = -\wt{\kappa}`); witnessed by
  `literal_3_12_counterexample`.
* `main.tex:703` (Eq. `(3.13)` / `\eqref{eq:thbwxy}`): `\wh{\wt{y}}` is printed with `- \wt{\kappa}`
  instead of `+ \wh{\wt{\kappa}}`; witnessed by `literal_3_13_counterexample` and
  `literal_3_13_nonconst_counterexample`.
-/

public section

namespace Papers.arxiv_2601_05565

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma matrix3_ext {R : Type*} {A B : Matrix (Fin 3) (Fin 3) R}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) :
    A = B :=
  Matrix.ext (fin3_forall (fin3_forall h00 h01 h02)
    (fin3_forall h10 h11 h12) (fin3_forall h20 h21 h22))

/-! ### `3 × 3` Lax pair, determinant normalization, and compatibility -/

section LaxPair

variable {K : Type*} [Field K]

/-- Generic `3 × 3` Lax transition matrix for the three-component lattice potential Boussinesq
system, with base field `w`, shifted fields `(ws, xs)`, base field `y`, lattice parameter `α`,
and spectral parameter `p`. -/
def bsqLaxMat (w ws xs y α p : K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![-ws, 1, 0], ![-xs, 0, 1], ![p ^ 3 - α ^ 3 + y * ws - w * xs, -y, w]]

theorem bsqLaxMat_def (w ws xs y α p : K) :
    bsqLaxMat w ws xs y α p =
      Matrix.of ![![-ws, 1, 0], ![-xs, 0, 1], ![p ^ 3 - α ^ 3 + y * ws - w * xs, -y, w]] := by
  rfl

@[simp] theorem bsqLaxMat_00 (w ws xs y α p : K) : bsqLaxMat w ws xs y α p 0 0 = -ws := by rfl
@[simp] theorem bsqLaxMat_01 (w ws xs y α p : K) : bsqLaxMat w ws xs y α p 0 1 = 1 := by rfl
@[simp] theorem bsqLaxMat_02 (w ws xs y α p : K) : bsqLaxMat w ws xs y α p 0 2 = 0 := by rfl
@[simp] theorem bsqLaxMat_10 (w ws xs y α p : K) : bsqLaxMat w ws xs y α p 1 0 = -xs := by rfl
@[simp] theorem bsqLaxMat_11 (w ws xs y α p : K) : bsqLaxMat w ws xs y α p 1 1 = 0 := by rfl
@[simp] theorem bsqLaxMat_12 (w ws xs y α p : K) : bsqLaxMat w ws xs y α p 1 2 = 1 := by rfl

@[simp]
theorem bsqLaxMat_20 (w ws xs y α p : K) :
    bsqLaxMat w ws xs y α p 2 0 = p ^ 3 - α ^ 3 + y * ws - w * xs := by rfl

@[simp] theorem bsqLaxMat_21 (w ws xs y α p : K) : bsqLaxMat w ws xs y α p 2 1 = -y := by rfl
@[simp] theorem bsqLaxMat_22 (w ws xs y α p : K) : bsqLaxMat w ws xs y α p 2 2 = w := by rfl

@[simp]
theorem bsqLaxMat_det (w ws xs y α p : K) :
    (bsqLaxMat w ws xs y α p).det = p ^ 3 - α ^ 3 := by
  rw [Matrix.det_fin_three]
  simp only [bsqLaxMat_00, bsqLaxMat_01, bsqLaxMat_02, bsqLaxMat_10, bsqLaxMat_11, bsqLaxMat_12,
    bsqLaxMat_20, bsqLaxMat_21, bsqLaxMat_22]
  ring

/-- `n`-direction `3 × 3` Lax matrix at lattice point `q`. -/
def bsqLaxU (w x y : ℤ × ℤ × ℤ → K) (α p : K) (q : ℤ × ℤ × ℤ) : Matrix (Fin 3) (Fin 3) K :=
  bsqLaxMat (w q) (shiftN w q) (shiftN x q) (y q) α p

/-- `m`-direction `3 × 3` Lax matrix at lattice point `q`. -/
def bsqLaxV (w x y : ℤ × ℤ × ℤ → K) (β p : K) (q : ℤ × ℤ × ℤ) : Matrix (Fin 3) (Fin 3) K :=
  bsqLaxMat (w q) (shiftM w q) (shiftM x q) (y q) β p

/-- `ℓ`-direction `3 × 3` Lax matrix at lattice point `q`. -/
def bsqLaxW (w x y : ℤ × ℤ × ℤ → K) (γ p : K) (q : ℤ × ℤ × ℤ) : Matrix (Fin 3) (Fin 3) K :=
  bsqLaxMat (w q) (shiftL w q) (shiftL x q) (y q) γ p

theorem bsqLaxU_def (w x y : ℤ × ℤ × ℤ → K) (α p : K) (q : ℤ × ℤ × ℤ) :
    bsqLaxU w x y α p q = Matrix.of
      ![![-(shiftN w q), 1, 0], ![-(shiftN x q), 0, 1],
        ![p ^ 3 - α ^ 3 + y q * shiftN w q - w q * shiftN x q, -(y q), w q]] := by rfl

theorem bsqLaxV_def (w x y : ℤ × ℤ × ℤ → K) (β p : K) (q : ℤ × ℤ × ℤ) :
    bsqLaxV w x y β p q = Matrix.of
      ![![-(shiftM w q), 1, 0], ![-(shiftM x q), 0, 1],
        ![p ^ 3 - β ^ 3 + y q * shiftM w q - w q * shiftM x q, -(y q), w q]] := by rfl

theorem bsqLaxW_def (w x y : ℤ × ℤ × ℤ → K) (γ p : K) (q : ℤ × ℤ × ℤ) :
    bsqLaxW w x y γ p q = Matrix.of
      ![![-(shiftL w q), 1, 0], ![-(shiftL x q), 0, 1],
        ![p ^ 3 - γ ^ 3 + y q * shiftL w q - w q * shiftL x q, -(y q), w q]] := by rfl

@[simp]
theorem bsqLaxU_apply (w x y : ℤ × ℤ × ℤ → K) (α p : K) (q : ℤ × ℤ × ℤ) :
    bsqLaxU w x y α p q = bsqLaxMat (w q) (shiftN w q) (shiftN x q) (y q) α p := by rfl

@[simp]
theorem bsqLaxV_apply (w x y : ℤ × ℤ × ℤ → K) (β p : K) (q : ℤ × ℤ × ℤ) :
    bsqLaxV w x y β p q = bsqLaxMat (w q) (shiftM w q) (shiftM x q) (y q) β p := by rfl

@[simp]
theorem bsqLaxW_apply (w x y : ℤ × ℤ × ℤ → K) (γ p : K) (q : ℤ × ℤ × ℤ) :
    bsqLaxW w x y γ p q = bsqLaxMat (w q) (shiftL w q) (shiftL x q) (y q) γ p := by rfl

theorem bsqLaxU_det (w x y : ℤ × ℤ × ℤ → K) (α p : K) (q : ℤ × ℤ × ℤ) :
    (bsqLaxU w x y α p q).det = p ^ 3 - α ^ 3 := by simp

theorem bsqLaxV_det (w x y : ℤ × ℤ × ℤ → K) (β p : K) (q : ℤ × ℤ × ℤ) :
    (bsqLaxV w x y β p q).det = p ^ 3 - β ^ 3 := by simp

theorem bsqLaxW_det (w x y : ℤ × ℤ × ℤ → K) (γ p : K) (q : ℤ × ℤ × ℤ) :
    (bsqLaxW w x y γ p q).det = p ^ 3 - γ ^ 3 := by simp

private lemma zstep_det_eq {f : ℤ → K} {c d : K}
    (hstep : ∀ k : ℤ, f (k + 1) = c * f k) (hc : c ≠ 0) (h0 : f 0 = d) :
    ∀ k : ℤ, f k = c ^ k * d := by
  intro k
  induction k using Int.induction_on with
  | zero => simpa using h0
  | succ j ih => rw [hstep (j : ℤ), ih, zpow_add_one₀ hc]; ring
  | pred j ih =>
    have hpred : c * f (-(j : ℤ) - 1) = f (-(j : ℤ)) := by
      simpa [sub_add_cancel] using (hstep (-(j : ℤ) - 1)).symm
    have hinv : c * (c ^ (-(j : ℤ) - 1) * d) = f (-(j : ℤ)) := by
      calc c * (c ^ (-(j : ℤ) - 1) * d) = (c ^ (1 : ℤ) * c ^ (-(j : ℤ) - 1)) * d := by
            simp [mul_assoc]
        _ = c ^ ((1 : ℤ) + (-(j : ℤ) - 1)) * d := by rw [← zpow_add₀ hc]
        _ = c ^ (-(j : ℤ)) * d := by ring_nf
        _ = f (-(j : ℤ)) := ih.symm
    exact mul_left_cancel₀ hc (hpred.trans hinv.symm)

/-- A fundamental matrix solution of the three-directional Lax system normalized to determinant `1`
at the origin satisfies `det Φ(n, m, ℓ) = (p^3 - α^3)^n (p^3 - β^3)^m (p^3 - γ^3)^ℓ`. -/
theorem bsqLax_det_normalization {w x y : ℤ × ℤ × ℤ → K} {α β γ p : K}
    {Φ : ℤ × ℤ × ℤ → Matrix (Fin 3) (Fin 3) K}
    (hU : ∀ q, shiftN Φ q = bsqLaxU w x y α p q * Φ q)
    (hV : ∀ q, shiftM Φ q = bsqLaxV w x y β p q * Φ q)
    (hW : ∀ q, shiftL Φ q = bsqLaxW w x y γ p q * Φ q)
    (h0 : (Φ (0, 0, 0)).det = 1) :
    ∀ n m l : ℤ,
      (Φ (n, m, l)).det =
        (p ^ 3 - α ^ 3) ^ n * (p ^ 3 - β ^ 3) ^ m * (p ^ 3 - γ ^ 3) ^ l := by
  have hstepN : ∀ n m l : ℤ, (Φ (n + 1, m, l)).det = (p ^ 3 - α ^ 3) * (Φ (n, m, l)).det :=
    fun n m l ↦ by
      simpa [shiftN_apply, Matrix.det_mul, bsqLaxU_det] using congrArg Matrix.det (hU (n, m, l))
  have hstepM : ∀ n m l : ℤ, (Φ (n, m + 1, l)).det = (p ^ 3 - β ^ 3) * (Φ (n, m, l)).det :=
    fun n m l ↦ by
      simpa [shiftM_apply, Matrix.det_mul, bsqLaxV_det] using congrArg Matrix.det (hV (n, m, l))
  have hstepL : ∀ n m l : ℤ, (Φ (n, m, l + 1)).det = (p ^ 3 - γ ^ 3) * (Φ (n, m, l)).det :=
    fun n m l ↦ by
      simpa [shiftL_apply, Matrix.det_mul, bsqLaxW_det] using congrArg Matrix.det (hW (n, m, l))
  have hα : p ^ 3 - α ^ 3 ≠ 0 := fun hz ↦ by
    have h1 := hstepN (-1) 0 0; simp [hz, h0] at h1
  have hβ : p ^ 3 - β ^ 3 ≠ 0 := fun hz ↦ by
    have h1 := hstepM 0 (-1) 0; simp [hz, h0] at h1
  have hγ : p ^ 3 - γ ^ 3 ≠ 0 := fun hz ↦ by
    have h1 := hstepL 0 0 (-1); simp [hz, h0] at h1
  have hl : ∀ l : ℤ, (Φ (0, 0, l)).det = (p ^ 3 - γ ^ 3) ^ l := fun l ↦ by
    simpa using zstep_det_eq (f := fun k ↦ (Φ (0, 0, k)).det) (fun k ↦ hstepL 0 0 k) hγ h0 l
  have hml : ∀ m l : ℤ, (Φ (0, m, l)).det = (p ^ 3 - β ^ 3) ^ m * (p ^ 3 - γ ^ 3) ^ l :=
    fun m l ↦ zstep_det_eq (f := fun k ↦ (Φ (0, k, l)).det) (fun k ↦ hstepM 0 k l) hβ (hl l) m
  intro n m l
  simpa [mul_assoc] using
    zstep_det_eq (f := fun k ↦ (Φ (k, m, l)).det) (fun k ↦ hstepN k m l) hα (hml m l) n

private lemma bsqLaxMat_compat_iff (w w1 w2 w12 x1 x2 x12 y y1 y2 a1 a2 p : K)
    (hden : w2 ≠ w1) :
    bsqLaxMat w1 w12 x12 y1 a2 p * bsqLaxMat w w1 x1 y a1 p =
      bsqLaxMat w2 w12 x12 y2 a1 p * bsqLaxMat w w2 x2 y a2 p ↔
      w12 = (x2 - x1) / (w2 - w1) ∧
      w = (y2 - y1) / (w2 - w1) ∧
      x12 = w * w12 - y + (a2 ^ 3 - a1 ^ 3) / (w2 - w1) := by
  have hne : w2 - w1 ≠ 0 := sub_ne_zero.mpr hden
  constructor
  · intro hmat
    have h00 : w12 * w1 - x1 = w12 * w2 - x2 := by
      have h := congrFun (congrFun hmat 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, bsqLaxMat_00, bsqLaxMat_01, bsqLaxMat_02,
        bsqLaxMat_10, bsqLaxMat_20] at h
      linear_combination h
    have h22 : w1 * w - y1 = w2 * w - y2 := by
      have h := congrFun (congrFun hmat 2) 2
      simp only [Matrix.mul_apply, Fin.sum_univ_three, bsqLaxMat_20, bsqLaxMat_21, bsqLaxMat_22,
        bsqLaxMat_02, bsqLaxMat_12] at h
      linear_combination h
    have h10 :
        x12 * w1 + (p ^ 3 - a1 ^ 3 + y * w1 - w * x1) =
          x12 * w2 + (p ^ 3 - a2 ^ 3 + y * w2 - w * x2) := by
      have h := congrFun (congrFun hmat 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_three, bsqLaxMat_10, bsqLaxMat_11, bsqLaxMat_12,
        bsqLaxMat_00, bsqLaxMat_20] at h
      linear_combination h
    have hw12 : w12 = (x2 - x1) / (w2 - w1) := by rw [eq_div_iff hne]; linear_combination -h00
    have hw : w = (y2 - y1) / (w2 - w1) := by rw [eq_div_iff hne]; linear_combination -h22
    have hx12 : x12 = w * w12 - y + (a2 ^ 3 - a1 ^ 3) / (w2 - w1) := by
      field_simp; linear_combination -h10 + w * h00
    exact ⟨hw12, hw, hx12⟩
  · rintro ⟨hw12, hw, hx12⟩
    rw [hx12, hw, hw12]
    apply matrix3_ext <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_three, bsqLaxMat_00, bsqLaxMat_01,
        bsqLaxMat_02, bsqLaxMat_10, bsqLaxMat_11, bsqLaxMat_12, bsqLaxMat_20, bsqLaxMat_21,
        bsqLaxMat_22]
    all_goals field_simp [hne]
    all_goals ring

/-- Zero-curvature compatibility in the `(n, m)` plane is equivalent to the three-component lpBSQ
equations when `wh ≠ wt`. -/
theorem bsqLax_compatibility_iff (w x y : ℤ × ℤ × ℤ → K) (α β p : K) (q : ℤ × ℤ × ℤ)
    (hden : shiftM w q ≠ shiftN w q) :
    shiftN (bsqLaxV w x y β p) q * bsqLaxU w x y α p q =
      shiftM (bsqLaxU w x y α p) q * bsqLaxV w x y β p q ↔
      shiftN (shiftM w) q = (shiftM x q - shiftN x q) / (shiftM w q - shiftN w q) ∧
      w q = (shiftM y q - shiftN y q) / (shiftM w q - shiftN w q) ∧
      shiftN (shiftM x) q =
        w q * shiftN (shiftM w) q - y q + (β ^ 3 - α ^ 3) / (shiftM w q - shiftN w q) := by
  rcases q with ⟨n, m, l⟩
  simp only [shiftN_apply, shiftM_apply, bsqLaxU_apply, bsqLaxV_apply] at hden ⊢
  simpa [add_assoc] using
    bsqLaxMat_compat_iff (w (n, m, l)) (w (n + 1, m, l)) (w (n, m + 1, l))
      (w (n + 1, m + 1, l)) (x (n + 1, m, l)) (x (n, m + 1, l)) (x (n + 1, m + 1, l))
      (y (n, m, l)) (y (n + 1, m, l)) (y (n, m + 1, l)) α β p hden

/-- Zero-curvature compatibility in the `(n, ℓ)` plane is equivalent to the `(n, ℓ)`-plane
three-component lpBSQ equations when `wb ≠ wt`. -/
theorem bsqLax_compatibility_nl_iff (w x y : ℤ × ℤ × ℤ → K) (α γ p : K) (q : ℤ × ℤ × ℤ)
    (hden : shiftL w q ≠ shiftN w q) :
    shiftN (bsqLaxW w x y γ p) q * bsqLaxU w x y α p q =
      shiftL (bsqLaxU w x y α p) q * bsqLaxW w x y γ p q ↔
      shiftN (shiftL w) q = (shiftL x q - shiftN x q) / (shiftL w q - shiftN w q) ∧
      w q = (shiftL y q - shiftN y q) / (shiftL w q - shiftN w q) ∧
      shiftN (shiftL x) q =
        w q * shiftN (shiftL w) q - y q + (γ ^ 3 - α ^ 3) / (shiftL w q - shiftN w q) := by
  rcases q with ⟨n, m, l⟩
  simp only [shiftN_apply, shiftL_apply, bsqLaxU_apply, bsqLaxW_apply] at hden ⊢
  simpa [add_assoc] using
    bsqLaxMat_compat_iff (w (n, m, l)) (w (n + 1, m, l)) (w (n, m, l + 1))
      (w (n + 1, m, l + 1)) (x (n + 1, m, l)) (x (n, m, l + 1)) (x (n + 1, m, l + 1))
      (y (n, m, l)) (y (n + 1, m, l)) (y (n, m, l + 1)) α γ p hden

/-- Zero-curvature compatibility in the `(m, ℓ)` plane is equivalent to the `(m, ℓ)`-plane
three-component lpBSQ equations when `wb ≠ wh`. -/
theorem bsqLax_compatibility_ml_iff (w x y : ℤ × ℤ × ℤ → K) (β γ p : K) (q : ℤ × ℤ × ℤ)
    (hden : shiftL w q ≠ shiftM w q) :
    shiftM (bsqLaxW w x y γ p) q * bsqLaxV w x y β p q =
      shiftL (bsqLaxV w x y β p) q * bsqLaxW w x y γ p q ↔
      shiftM (shiftL w) q = (shiftL x q - shiftM x q) / (shiftL w q - shiftM w q) ∧
      w q = (shiftL y q - shiftM y q) / (shiftL w q - shiftM w q) ∧
      shiftM (shiftL x) q =
        w q * shiftM (shiftL w) q - y q + (γ ^ 3 - β ^ 3) / (shiftL w q - shiftM w q) := by
  rcases q with ⟨n, m, l⟩
  simp only [shiftM_apply, shiftL_apply, bsqLaxV_apply, bsqLaxW_apply] at hden ⊢
  simpa [add_assoc] using
    bsqLaxMat_compat_iff (w (n, m, l)) (w (n, m + 1, l)) (w (n, m, l + 1))
      (w (n, m + 1, l + 1)) (x (n, m + 1, l)) (x (n, m, l + 1)) (x (n, m + 1, l + 1))
      (y (n, m, l)) (y (n, m + 1, l)) (y (n, m, l + 1)) β γ p hden

end LaxPair

/-! ### Three-component lpBSQ system and evolutionary form -/

section ThreeComp

variable {K : Type*} [Field K]

/-- Three-component lattice potential Boussinesq equations with respect to two lattice shift
operators `s₁` and `s₂` and parameters `α` and `β`. -/
def LpBSQ3CompOn {ι : Type*} (s₁ s₂ : (ι → K) → (ι → K)) (w x y : ι → K) (α β : K) : Prop :=
  ∀ q : ι,
    s₁ (s₂ w) q = (s₂ x q - s₁ x q) / (s₂ w q - s₁ w q) ∧
    w q = (s₂ y q - s₁ y q) / (s₂ w q - s₁ w q) ∧
    s₁ (s₂ x) q = w q * s₁ (s₂ w) q - y q + (β ^ 3 - α ^ 3) / (s₂ w q - s₁ w q)

theorem lpBSQ3CompOn_def {ι : Type*} (s₁ s₂ : (ι → K) → (ι → K))
    (w x y : ι → K) (α β : K) :
    LpBSQ3CompOn s₁ s₂ w x y α β =
      (∀ q : ι,
        s₁ (s₂ w) q = (s₂ x q - s₁ x q) / (s₂ w q - s₁ w q) ∧
        w q = (s₂ y q - s₁ y q) / (s₂ w q - s₁ w q) ∧
        s₁ (s₂ x) q = w q * s₁ (s₂ w) q - y q + (β ^ 3 - α ^ 3) / (s₂ w q - s₁ w q)) := by rfl

theorem lpBSQ3CompOn_iff {ι : Type*} (s₁ s₂ : (ι → K) → (ι → K))
    (w x y : ι → K) (α β : K) :
    LpBSQ3CompOn s₁ s₂ w x y α β ↔
      ∀ q : ι,
        s₁ (s₂ w) q = (s₂ x q - s₁ x q) / (s₂ w q - s₁ w q) ∧
        w q = (s₂ y q - s₁ y q) / (s₂ w q - s₁ w q) ∧
        s₁ (s₂ x) q = w q * s₁ (s₂ w) q - y q + (β ^ 3 - α ^ 3) / (s₂ w q - s₁ w q) := by rfl

theorem lpBSQ3CompOn_swap {ι : Type*} {s₁ s₂ : (ι → K) → (ι → K)}
    (hcomm : ∀ f : ι → K, s₁ (s₂ f) = s₂ (s₁ f)) {w x y : ι → K} {α β : K} :
    LpBSQ3CompOn s₁ s₂ w x y α β ↔ LpBSQ3CompOn s₂ s₁ w x y β α := by
  rw [lpBSQ3CompOn_iff, lpBSQ3CompOn_iff]
  have hswap : ∀ a b c d : K, (a - b) / (c - d) = (b - a) / (d - c) := fun a b c d ↦ by
    rw [← neg_sub b a, ← neg_sub d c, neg_div_neg_eq]
  constructor <;> intro h q <;> rcases h q with ⟨h1, h2, h3⟩
  · exact ⟨by rw [← hcomm w, h1, hswap], by rw [h2, hswap],
      by rw [← hcomm x, ← hcomm w, h3, hswap (β ^ 3) (α ^ 3)]⟩
  · exact ⟨by rw [hcomm w, h1, hswap], by rw [h2, hswap],
      by rw [hcomm x, hcomm w, h3, hswap (α ^ 3) (β ^ 3)]⟩

/-- Three-component lpBSQ system on a 2D integer lattice `ℤ × ℤ`. -/
def LpBSQ3Comp2D (w x y : ℤ × ℤ → K) (α β : K) : Prop :=
  LpBSQ3CompOn shift2N shift2M w x y α β

theorem lpBSQ3Comp2D_def (w x y : ℤ × ℤ → K) (α β : K) :
    LpBSQ3Comp2D w x y α β = LpBSQ3CompOn shift2N shift2M w x y α β := by rfl

@[simp]
theorem lpBSQ3Comp2D_iff (w x y : ℤ × ℤ → K) (α β : K) :
    LpBSQ3Comp2D w x y α β ↔
      ∀ p : ℤ × ℤ,
        shift2N (shift2M w) p = (shift2M x p - shift2N x p) / (shift2M w p - shift2N w p) ∧
        w p = (shift2M y p - shift2N y p) / (shift2M w p - shift2N w p) ∧
        shift2N (shift2M x) p =
          w p * shift2N (shift2M w) p - y p + (β ^ 3 - α ^ 3) / (shift2M w p - shift2N w p) := by
  rfl

/-- Three-component lpBSQ system across all three coordinate planes `(n, m)`, `(n, ℓ)`, `(m, ℓ)`
on a 3D integer lattice `ℤ × ℤ × ℤ`. -/
def LpBSQ3Comp3D (w x y : ℤ × ℤ × ℤ → K) (α β γ : K) : Prop :=
  LpBSQ3CompOn shiftN shiftM w x y α β ∧
  LpBSQ3CompOn shiftN shiftL w x y α γ ∧
  LpBSQ3CompOn shiftM shiftL w x y β γ

theorem lpBSQ3Comp3D_def (w x y : ℤ × ℤ × ℤ → K) (α β γ : K) :
    LpBSQ3Comp3D w x y α β γ =
      (LpBSQ3CompOn shiftN shiftM w x y α β ∧
       LpBSQ3CompOn shiftN shiftL w x y α γ ∧
       LpBSQ3CompOn shiftM shiftL w x y β γ) := by rfl

@[simp]
theorem lpBSQ3Comp3D_iff (w x y : ℤ × ℤ × ℤ → K) (α β γ : K) :
    LpBSQ3Comp3D w x y α β γ ↔
      LpBSQ3CompOn shiftN shiftM w x y α β ∧
      LpBSQ3CompOn shiftN shiftL w x y α γ ∧
      LpBSQ3CompOn shiftM shiftL w x y β γ := by rfl

theorem lpBSQ3Comp2D_sliceNM {w x y : ℤ × ℤ × ℤ → K} {α β γ : K}
    (h : LpBSQ3Comp3D w x y α β γ) (l : ℤ) :
    LpBSQ3Comp2D (sliceNM w l) (sliceNM x l) (sliceNM y l) α β := by
  rw [lpBSQ3Comp3D_iff, lpBSQ3CompOn_iff] at h
  rw [lpBSQ3Comp2D_iff]
  intro ⟨n, m⟩
  simpa [sliceNM_apply, shiftN_apply, shiftM_apply, shift2N_apply, shift2M_apply] using
    h.1 (n, m, l)

/-- Evolutionary form of the 2D three-component lpBSQ system with auxiliary field `κ`. -/
def LpBSQ3CompEv2D (w x y κ : ℤ × ℤ → K) (α β : K) : Prop :=
  ∀ p : ℤ × ℤ,
    x p = w p * shift2N w p - shift2N y p + shift2N κ p ∧
    x p = w p * shift2M w p - shift2M y p + shift2M κ p ∧
    shift2N (shift2M x) p =
      w p * shift2N (shift2M w) p - y p + (β ^ 3 - α ^ 3) / (shift2M w p - shift2N w p)

theorem lpBSQ3CompEv2D_def (w x y κ : ℤ × ℤ → K) (α β : K) :
    LpBSQ3CompEv2D w x y κ α β =
      (∀ p : ℤ × ℤ,
        x p = w p * shift2N w p - shift2N y p + shift2N κ p ∧
        x p = w p * shift2M w p - shift2M y p + shift2M κ p ∧
        shift2N (shift2M x) p =
          w p * shift2N (shift2M w) p - y p + (β ^ 3 - α ^ 3) / (shift2M w p - shift2N w p)) := by
  rfl

@[simp]
theorem lpBSQ3CompEv2D_iff (w x y κ : ℤ × ℤ → K) (α β : K) :
    LpBSQ3CompEv2D w x y κ α β ↔
      ∀ p : ℤ × ℤ,
        x p = w p * shift2N w p - shift2N y p + shift2N κ p ∧
        x p = w p * shift2M w p - shift2M y p + shift2M κ p ∧
        shift2N (shift2M x) p =
          w p * shift2N (shift2M w) p - y p + (β ^ 3 - α ^ 3) / (shift2M w p - shift2N w p) := by
  rfl

/-- Evolutionary form on the `(n, m)` slice of a 3D lattice. -/
def LpBSQ3CompEvNM (w x y κ : ℤ × ℤ × ℤ → K) (α β : K) : Prop :=
  ∀ q : ℤ × ℤ × ℤ,
    x q = w q * shiftN w q - shiftN y q + shiftN κ q ∧
    x q = w q * shiftM w q - shiftM y q + shiftM κ q ∧
    shiftN (shiftM x) q =
      w q * shiftN (shiftM w) q - y q + (β ^ 3 - α ^ 3) / (shiftM w q - shiftN w q)

theorem lpBSQ3CompEvNM_def (w x y κ : ℤ × ℤ × ℤ → K) (α β : K) :
    LpBSQ3CompEvNM w x y κ α β =
      (∀ q : ℤ × ℤ × ℤ,
        x q = w q * shiftN w q - shiftN y q + shiftN κ q ∧
        x q = w q * shiftM w q - shiftM y q + shiftM κ q ∧
        shiftN (shiftM x) q =
          w q * shiftN (shiftM w) q - y q + (β ^ 3 - α ^ 3) / (shiftM w q - shiftN w q)) := by
  rfl

@[simp]
theorem lpBSQ3CompEvNM_iff (w x y κ : ℤ × ℤ × ℤ → K) (α β : K) :
    LpBSQ3CompEvNM w x y κ α β ↔
      ∀ q : ℤ × ℤ × ℤ,
        x q = w q * shiftN w q - shiftN y q + shiftN κ q ∧
        x q = w q * shiftM w q - shiftM y q + shiftM κ q ∧
        shiftN (shiftM x) q =
          w q * shiftN (shiftM w) q - y q + (β ^ 3 - α ^ 3) / (shiftM w q - shiftN w q) := by
  rfl

/-- Full 3D evolutionary form of the three-component lpBSQ system with auxiliary field `κ`. -/
def LpBSQ3CompEv (w x y κ : ℤ × ℤ × ℤ → K) (α β γ : K) : Prop :=
  ∀ q : ℤ × ℤ × ℤ,
    x q = w q * shiftN w q - shiftN y q + shiftN κ q ∧
    x q = w q * shiftM w q - shiftM y q + shiftM κ q ∧
    x q = w q * shiftL w q - shiftL y q + shiftL κ q ∧
    shiftN (shiftM x) q =
      w q * shiftN (shiftM w) q - y q + (β ^ 3 - α ^ 3) / (shiftM w q - shiftN w q) ∧
    shiftN (shiftL x) q =
      w q * shiftN (shiftL w) q - y q + (γ ^ 3 - α ^ 3) / (shiftL w q - shiftN w q) ∧
    shiftM (shiftL x) q =
      w q * shiftM (shiftL w) q - y q + (γ ^ 3 - β ^ 3) / (shiftL w q - shiftM w q)

theorem lpBSQ3CompEv_def (w x y κ : ℤ × ℤ × ℤ → K) (α β γ : K) :
    LpBSQ3CompEv w x y κ α β γ =
      (∀ q : ℤ × ℤ × ℤ,
        x q = w q * shiftN w q - shiftN y q + shiftN κ q ∧
        x q = w q * shiftM w q - shiftM y q + shiftM κ q ∧
        x q = w q * shiftL w q - shiftL y q + shiftL κ q ∧
        shiftN (shiftM x) q =
          w q * shiftN (shiftM w) q - y q + (β ^ 3 - α ^ 3) / (shiftM w q - shiftN w q) ∧
        shiftN (shiftL x) q =
          w q * shiftN (shiftL w) q - y q + (γ ^ 3 - α ^ 3) / (shiftL w q - shiftN w q) ∧
        shiftM (shiftL x) q =
          w q * shiftM (shiftL w) q - y q + (γ ^ 3 - β ^ 3) / (shiftL w q - shiftM w q)) := by
  rfl

@[simp]
theorem lpBSQ3CompEv_iff (w x y κ : ℤ × ℤ × ℤ → K) (α β γ : K) :
    LpBSQ3CompEv w x y κ α β γ ↔
      ∀ q : ℤ × ℤ × ℤ,
        x q = w q * shiftN w q - shiftN y q + shiftN κ q ∧
        x q = w q * shiftM w q - shiftM y q + shiftM κ q ∧
        x q = w q * shiftL w q - shiftL y q + shiftL κ q ∧
        shiftN (shiftM x) q =
          w q * shiftN (shiftM w) q - y q + (β ^ 3 - α ^ 3) / (shiftM w q - shiftN w q) ∧
        shiftN (shiftL x) q =
          w q * shiftN (shiftL w) q - y q + (γ ^ 3 - α ^ 3) / (shiftL w q - shiftN w q) ∧
        shiftM (shiftL x) q =
          w q * shiftM (shiftL w) q - y q + (γ ^ 3 - β ^ 3) / (shiftL w q - shiftM w q) := by
  rfl

/-- Repaired elementary square evolutionary step producing `(w₁₂, x₁₂, y₁₂)` from initial
fields `(w, y)`, shifted edges `(w₁, x₁)`, `(w₂, x₂)`, doubly shifted auxiliary constant `κ'`,
and lattice parameters `α₁, α₂`. -/
def lpBSQ3CompStep (w w₁ w₂ x₁ x₂ y κ' α₁ α₂ : K) : K × K × K :=
  ((x₂ - x₁) / (w₂ - w₁),
   (w * (x₂ - x₁) + α₂ ^ 3 - α₁ ^ 3) / (w₂ - w₁) - y,
   (w₁ * x₂ - w₂ * x₁) / (w₂ - w₁) + κ')

theorem lpBSQ3CompStep_def (w w₁ w₂ x₁ x₂ y κ' α₁ α₂ : K) :
    lpBSQ3CompStep w w₁ w₂ x₁ x₂ y κ' α₁ α₂ =
      ((x₂ - x₁) / (w₂ - w₁),
       (w * (x₂ - x₁) + α₂ ^ 3 - α₁ ^ 3) / (w₂ - w₁) - y,
       (w₁ * x₂ - w₂ * x₁) / (w₂ - w₁) + κ') := by rfl

@[simp]
theorem lpBSQ3CompStep_fst (w w₁ w₂ x₁ x₂ y κ' α₁ α₂ : K) :
    (lpBSQ3CompStep w w₁ w₂ x₁ x₂ y κ' α₁ α₂).1 = (x₂ - x₁) / (w₂ - w₁) := by rfl

@[simp]
theorem lpBSQ3CompStep_snd_fst (w w₁ w₂ x₁ x₂ y κ' α₁ α₂ : K) :
    (lpBSQ3CompStep w w₁ w₂ x₁ x₂ y κ' α₁ α₂).2.1 =
      (w * (x₂ - x₁) + α₂ ^ 3 - α₁ ^ 3) / (w₂ - w₁) - y := by rfl

@[simp]
theorem lpBSQ3CompStep_snd_snd (w w₁ w₂ x₁ x₂ y κ' α₁ α₂ : K) :
    (lpBSQ3CompStep w w₁ w₂ x₁ x₂ y κ' α₁ α₂).2.2 =
      (w₁ * x₂ - w₂ * x₁) / (w₂ - w₁) + κ' := by rfl

theorem lpBSQ3CompStep_eq_split (w w₁ w₂ x₁ x₂ y κ' α₁ α₂ : K) :
    (lpBSQ3CompStep w w₁ w₂ x₁ x₂ y κ' α₁ α₂).2.1 =
      w * ((x₂ - x₁) / (w₂ - w₁)) - y + (α₂ ^ 3 - α₁ ^ 3) / (w₂ - w₁) := by
  rw [lpBSQ3CompStep_snd_fst]
  by_cases h : w₂ - w₁ = 0
  · simp [h]
  · field_simp; ring

/-- The repaired evolutionary step satisfies the shifted edge equations and the mixed `x` equation
for arbitrary `(w, w₁, w₂, x₁, x₂, y, κ', α₁, α₂)` with `w₂ ≠ w₁`. -/
theorem lpBSQ3CompStep_spec {w w₁ w₂ x₁ x₂ y κ' α₁ α₂ : K} (hden : w₂ ≠ w₁) :
    let step := lpBSQ3CompStep w w₁ w₂ x₁ x₂ y κ' α₁ α₂
    step.1 = (x₂ - x₁) / (w₂ - w₁) ∧
    step.2.1 = w * step.1 - y + (α₂ ^ 3 - α₁ ^ 3) / (w₂ - w₁) ∧
    x₁ = w₁ * step.1 - step.2.2 + κ' ∧
    x₂ = w₂ * step.1 - step.2.2 + κ' := by
  have hne : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr hden
  dsimp only
  refine ⟨rfl, lpBSQ3CompStep_eq_split w w₁ w₂ x₁ x₂ y κ' α₁ α₂, ?_, ?_⟩ <;>
    · simp only [lpBSQ3CompStep_fst, lpBSQ3CompStep_snd_snd]; field_simp; ring

/-- Any solution of the `(n, m)` evolutionary system with `shiftM w q ≠ shiftN w q` updates via
`lpBSQ3CompStep` with `κ' = shiftM (shiftN κ) q`. -/
theorem lpBSQ3CompEvNM_step {w x y κ : ℤ × ℤ × ℤ → K} {α β : K}
    (h : LpBSQ3CompEvNM w x y κ α β) (q : ℤ × ℤ × ℤ) (hden : shiftM w q ≠ shiftN w q) :
    (shiftN (shiftM w) q, shiftN (shiftM x) q, shiftN (shiftM y) q) =
      lpBSQ3CompStep (w q) (shiftN w q) (shiftM w q) (shiftN x q) (shiftM x q)
        (y q) (shiftM (shiftN κ) q) α β := by
  rcases q with ⟨n, m, l⟩
  have hne : shiftM w (n, m, l) - shiftN w (n, m, l) ≠ 0 := sub_ne_zero.mpr hden
  rw [lpBSQ3CompEvNM_iff] at h
  have h00 := h (n, m, l)
  have h01 := (h (n, m + 1, l)).1
  have h10 := (h (n + 1, m, l)).2.1
  simp only [shiftN_apply, shiftM_apply] at h00 h01 h10 hne ⊢
  have hw12 : w (n + 1, m + 1, l) =
      (x (n, m + 1, l) - x (n + 1, m, l)) / (w (n, m + 1, l) - w (n + 1, m, l)) := by
    rw [eq_div_iff hne]; linear_combination h10 - h01
  have hx12 : x (n + 1, m + 1, l) =
      (w (n, m, l) * (x (n, m + 1, l) - x (n + 1, m, l)) + β ^ 3 - α ^ 3) /
        (w (n, m + 1, l) - w (n + 1, m, l)) - y (n, m, l) := by
    rw [h00.2.2, hw12]; field_simp; ring
  have hy12 : y (n + 1, m + 1, l) =
      (w (n + 1, m, l) * x (n, m + 1, l) - w (n, m + 1, l) * x (n + 1, m, l)) /
        (w (n, m + 1, l) - w (n + 1, m, l)) + κ (n + 1, m + 1, l) := by
    have hy12_sub : y (n + 1, m + 1, l) - κ (n + 1, m + 1, l) =
        (w (n + 1, m, l) * x (n, m + 1, l) - w (n, m + 1, l) * x (n + 1, m, l)) /
          (w (n, m + 1, l) - w (n + 1, m, l)) := by
      rw [eq_div_iff hne]
      linear_combination w (n, m + 1, l) * h10 - w (n + 1, m, l) * h01
    exact eq_add_of_sub_eq hy12_sub
  rw [lpBSQ3CompStep_def]
  exact Prod.ext hw12 (Prod.ext hx12 hy12)

private lemma lpBSQ_mu_step {ι : Type*} (σ₁ σ₂ : ι → ι)
    (hcomm : ∀ q, σ₁ (σ₂ q) = σ₂ (σ₁ q)) {w x y : ι → K} {α β : K}
    (hsol : LpBSQ3CompOn (fun f q ↦ f (σ₁ q)) (fun f q ↦ f (σ₂ q)) w x y α β)
    (hden : ∀ q, w (σ₂ q) ≠ w (σ₁ q)) :
    (∀ q, w q * (w (σ₂ q) - w (σ₁ q)) = y (σ₂ q) - y (σ₁ q)) ∧
    (∀ q,
      (w (σ₂ q) * w (σ₁ (σ₂ q)) - x (σ₂ q) - y (σ₁ (σ₂ q))) =
      (w (σ₁ q) * w (σ₁ (σ₁ q)) - x (σ₁ q) - y (σ₁ (σ₁ q)))) := by
  rw [lpBSQ3CompOn_iff] at hsol
  have hy : ∀ q, w q * (w (σ₂ q) - w (σ₁ q)) = y (σ₂ q) - y (σ₁ q) := fun q ↦ by
    have h2 := (hsol q).2.1
    rw [eq_div_iff (sub_ne_zero.mpr (hden q))] at h2
    exact h2
  refine ⟨hy, fun q ↦ ?_⟩
  have h1 := (hsol q).1
  rw [eq_div_iff (sub_ne_zero.mpr (hden q))] at h1
  dsimp only at h1
  rw [← hcomm q] at h1
  have hy1 := hy (σ₁ q)
  rw [← hcomm q] at hy1
  linear_combination h1 + hy1

private lemma lpBSQ_3comp_of_ev_step {w w1 w2 w12 x x1 x2 x12 y y1 y2 y12 k1 k2 k12 a1 a2 : K}
    (hden : w2 ≠ w1) (hk : k2 = k1)
    (h00a : x = w * w1 - y1 + k1) (h00b : x = w * w2 - y2 + k2)
    (h01 : x2 = w2 * w12 - y12 + k12) (h10 : x1 = w1 * w12 - y12 + k12)
    (h00c : x12 = w * w12 - y + (a2 ^ 3 - a1 ^ 3) / (w2 - w1)) :
    w12 = (x2 - x1) / (w2 - w1) ∧ w = (y2 - y1) / (w2 - w1) ∧
    x12 = w * w12 - y + (a2 ^ 3 - a1 ^ 3) / (w2 - w1) := by
  have hne : w2 - w1 ≠ 0 := sub_ne_zero.mpr hden
  refine ⟨?_, ?_, h00c⟩
  · rw [eq_div_iff hne]; linear_combination h10 - h01
  · rw [eq_div_iff hne]
    calc w * (w2 - w1) = (w * w2 - y2 + k2) - (w * w1 - y1 + k1) + (y2 - y1) := by
          rw [hk]; ring
      _ = y2 - y1 := by rw [← h00b, ← h00a]; ring

/-- Equivalence between the 2D three-component lpBSQ system and the 2D evolutionary system with
a characteristic-diagonal function `κ`. -/
theorem lpBSQ3Comp2D_iff_exists_ev {w x y : ℤ × ℤ → K} {α β : K}
    (hden : ∀ p : ℤ × ℤ, shift2M w p ≠ shift2N w p) :
    LpBSQ3Comp2D w x y α β ↔ ∃ κ : ℤ × ℤ → K, IsDiagConst2 κ ∧ LpBSQ3CompEv2D w x y κ α β := by
  constructor
  · intro h
    have hsol : LpBSQ3CompOn (fun f (q : ℤ × ℤ) ↦ f (q.1 + 1, q.2))
        (fun f (q : ℤ × ℤ) ↦ f (q.1, q.2 + 1)) w x y α β := by
      rw [lpBSQ3CompOn_iff]; rw [lpBSQ3Comp2D_iff] at h
      intro ⟨n, m⟩; simpa [shift2N_apply, shift2M_apply] using h (n, m)
    obtain ⟨hy, hμ⟩ := lpBSQ_mu_step (fun q : ℤ × ℤ ↦ (q.1 + 1, q.2))
      (fun q : ℤ × ℤ ↦ (q.1, q.2 + 1)) (fun _ ↦ rfl) hsol
      (fun ⟨n, m⟩ ↦ by simpa [shift2N_apply, shift2M_apply] using hden (n, m))
    let μ : ℤ × ℤ → K := fun q ↦ w q * shift2N w q - x q - shift2N y q
    let κ : ℤ × ℤ → K := fun q ↦ -unShift2N μ q
    have hκ : IsDiagConst2 κ := by
      rw [isDiagConst2_iff]; funext ⟨n, m⟩
      have hm := hμ (n - 1, m); dsimp only [κ, μ]
      simp only [shift2N_apply, shift2M_apply, unShift2N_apply, sub_add_cancel,
        add_sub_cancel_right] at hm ⊢
      exact neg_inj.mpr hm.symm
    refine ⟨κ, hκ, ?_⟩
    rw [lpBSQ3Comp2D_iff] at h; rw [lpBSQ3CompEv2D_iff]; intro ⟨n, m⟩
    have hκn : shift2N κ (n, m) = -μ (n, m) := by
      dsimp only [κ]; simp [shift2N_apply, unShift2N_apply]
    have hκm : shift2M κ (n, m) = shift2N κ (n, m) := by
      have h0 := congrFun (isDiagConst2_iff.mp hκ) (n, m)
      simpa [shift2N_apply, shift2M_apply] using h0.symm
    refine ⟨by rw [hκn]; dsimp only [μ, shift2N_apply]; ring, ?_, (h (n, m)).2.2⟩
    have h2 := hy (n, m)
    rw [hκm, hκn]; dsimp only [μ]
    simp only [shift2N_apply, shift2M_apply] at h2 ⊢
    calc x (n, m) = w (n, m) * w (n + 1, m) - y (n + 1, m) -
            (w (n, m) * w (n + 1, m) - x (n, m) - y (n + 1, m)) := by ring
      _ = w (n, m) * w (n, m + 1) - y (n, m + 1) +
            -(w (n, m) * w (n + 1, m) - x (n, m) - y (n + 1, m)) := by
          linear_combination -h2
  · rintro ⟨κ, hκ, hev⟩
    rw [isDiagConst2_iff] at hκ; rw [lpBSQ3CompEv2D_iff] at hev; rw [lpBSQ3Comp2D_iff]
    intro ⟨n, m⟩
    have h00 := hev (n, m); have h01 := (hev (n, m + 1)).1; have h10 := (hev (n + 1, m)).2.1
    have hκ00 : shift2M κ (n, m) = shift2N κ (n, m) := by
      simpa [shift2N_apply, shift2M_apply] using congrFun hκ.symm (n, m)
    simp only [shift2N_apply, shift2M_apply] at h00 h01 h10 hκ00 ⊢
    exact lpBSQ_3comp_of_ev_step (by simpa [shift2N_apply, shift2M_apply] using hden (n, m))
      hκ00 h00.1 h00.2.1 h01 h10 h00.2.2

/-- Reformulation of `lpBSQ3Comp2D_iff_exists_ev` using an explicit single-variable function
`φ (n + m)` via `isDiagConst2_iff_exists`. -/
theorem lpBSQ3Comp2D_iff_exists_diagFun {w x y : ℤ × ℤ → K} {α β : K}
    (hden : ∀ p : ℤ × ℤ, shift2M w p ≠ shift2N w p) :
    LpBSQ3Comp2D w x y α β ↔
      ∃ φ : ℤ → K, LpBSQ3CompEv2D w x y (fun p ↦ φ (p.1 + p.2)) α β := by
  rw [lpBSQ3Comp2D_iff_exists_ev hden]
  constructor
  · rintro ⟨κ, hκ, hev⟩
    obtain ⟨φ, hφ⟩ := (isDiagConst2_iff_exists).mp hκ
    have hκeq : κ = fun p : ℤ × ℤ ↦ φ (p.1 + p.2) := by funext ⟨n, m⟩; exact hφ n m
    exact ⟨φ, hκeq ▸ hev⟩
  · rintro ⟨φ, hev⟩
    refine ⟨fun p ↦ φ (p.1 + p.2), ?_, hev⟩
    rw [isDiagConst2_iff_exists]; exact ⟨φ, fun _ _ ↦ rfl⟩

/-- Slice equivalence on the `(n, m)` plane of a 3D lattice. -/
theorem lpBSQ3CompOn_nm_iff_exists_ev {w x y : ℤ × ℤ × ℤ → K} {α β : K}
    (hden : ∀ q : ℤ × ℤ × ℤ, shiftM w q ≠ shiftN w q) :
    LpBSQ3CompOn shiftN shiftM w x y α β ↔
      ∃ κ : ℤ × ℤ × ℤ → K, shiftN κ = shiftM κ ∧ LpBSQ3CompEvNM w x y κ α β := by
  constructor
  · intro h
    have hsol :
        LpBSQ3CompOn (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1 + 1, q.2.1, q.2.2))
          (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1, q.2.1 + 1, q.2.2)) w x y α β := by
      rw [lpBSQ3CompOn_iff] at h ⊢; intro ⟨n, m, l⟩
      simpa [shiftN_apply, shiftM_apply] using h (n, m, l)
    obtain ⟨hy, hμ⟩ := lpBSQ_mu_step
      (fun q : ℤ × ℤ × ℤ ↦ (q.1 + 1, q.2.1, q.2.2))
      (fun q : ℤ × ℤ × ℤ ↦ (q.1, q.2.1 + 1, q.2.2)) (fun _ ↦ rfl) hsol
      (fun ⟨n, m, l⟩ ↦ by simpa [shiftN_apply, shiftM_apply] using hden (n, m, l))
    let μ : ℤ × ℤ × ℤ → K := fun q ↦ w q * shiftN w q - x q - shiftN y q
    let κ : ℤ × ℤ × ℤ → K := fun q ↦ -unShiftN μ q
    have hκ : shiftN κ = shiftM κ := by
      funext ⟨n, m, l⟩
      have hm := hμ (n - 1, m, l); dsimp only [κ, μ]
      simp only [shiftN_apply, shiftM_apply, unShiftN_apply, sub_add_cancel,
        add_sub_cancel_right] at hm ⊢
      exact neg_inj.mpr hm.symm
    refine ⟨κ, hκ, ?_⟩
    rw [lpBSQ3CompOn_iff] at h; rw [lpBSQ3CompEvNM_iff]; intro ⟨n, m, l⟩
    have hκn : shiftN κ (n, m, l) = -μ (n, m, l) := by
      dsimp only [κ]; simp [shiftN_apply, unShiftN_apply]
    have hκm : shiftM κ (n, m, l) = shiftN κ (n, m, l) := by
      simpa [shiftN_apply, shiftM_apply] using congrFun hκ.symm (n, m, l)
    refine ⟨by rw [hκn]; dsimp only [μ, shiftN_apply]; ring, ?_, (h (n, m, l)).2.2⟩
    have h2 := hy (n, m, l)
    rw [hκm, hκn]; dsimp only [μ]
    simp only [shiftN_apply, shiftM_apply] at h2 ⊢
    calc x (n, m, l) = w (n, m, l) * w (n + 1, m, l) - y (n + 1, m, l) -
            (w (n, m, l) * w (n + 1, m, l) - x (n, m, l) - y (n + 1, m, l)) := by ring
      _ = w (n, m, l) * w (n, m + 1, l) - y (n, m + 1, l) +
            -(w (n, m, l) * w (n + 1, m, l) - x (n, m, l) - y (n + 1, m, l)) := by
          linear_combination -h2
  · rintro ⟨κ, hκ, hev⟩
    rw [lpBSQ3CompEvNM_iff] at hev; rw [lpBSQ3CompOn_iff]; intro ⟨n, m, l⟩
    have h00 := hev (n, m, l); have h01 := (hev (n, m + 1, l)).1
    have h10 := (hev (n + 1, m, l)).2.1
    have hκ00 : shiftM κ (n, m, l) = shiftN κ (n, m, l) := by
      simpa [shiftN_apply, shiftM_apply] using congrFun hκ.symm (n, m, l)
    simp only [shiftN_apply, shiftM_apply] at h00 h01 h10 hκ00 ⊢
    exact lpBSQ_3comp_of_ev_step (by simpa [shiftN_apply, shiftM_apply] using hden (n, m, l))
      hκ00 h00.1 h00.2.1 h01 h10 h00.2.2

/-- Equivalence between the 3D three-component lpBSQ system and the 3D evolutionary system with
a characteristic-diagonal function `κ` (`IsDiagConst κ`). -/
theorem lpBSQ3Comp3D_iff_exists_ev {w x y : ℤ × ℤ × ℤ → K} {α β γ : K}
    (hnm : ∀ q : ℤ × ℤ × ℤ, shiftM w q ≠ shiftN w q)
    (hnl : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftN w q)
    (hml : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftM w q) :
    LpBSQ3Comp3D w x y α β γ ↔ ∃ κ : ℤ × ℤ × ℤ → K, IsDiagConst κ ∧ LpBSQ3CompEv w x y κ α β γ := by
  constructor
  · intro h
    rw [lpBSQ3Comp3D_iff] at h; rcases h with ⟨h3nm, h3nl, h3ml⟩
    have hsolM :
        LpBSQ3CompOn (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1 + 1, q.2.1, q.2.2))
          (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1, q.2.1 + 1, q.2.2)) w x y α β := by
      rw [lpBSQ3CompOn_iff] at h3nm ⊢; intro ⟨n, m, l⟩
      simpa [shiftN_apply, shiftM_apply] using h3nm (n, m, l)
    have hsolL :
        LpBSQ3CompOn (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1 + 1, q.2.1, q.2.2))
          (fun f (q : ℤ × ℤ × ℤ) ↦ f (q.1, q.2.1, q.2.2 + 1)) w x y α γ := by
      rw [lpBSQ3CompOn_iff] at h3nl ⊢; intro ⟨n, m, l⟩
      simpa [shiftN_apply, shiftL_apply] using h3nl (n, m, l)
    obtain ⟨hyM, hμM⟩ := lpBSQ_mu_step
      (fun q : ℤ × ℤ × ℤ ↦ (q.1 + 1, q.2.1, q.2.2))
      (fun q : ℤ × ℤ × ℤ ↦ (q.1, q.2.1 + 1, q.2.2)) (fun _ ↦ rfl) hsolM
      (fun ⟨n, m, l⟩ ↦ by simpa [shiftN_apply, shiftM_apply] using hnm (n, m, l))
    obtain ⟨hyL, hμL⟩ := lpBSQ_mu_step
      (fun q : ℤ × ℤ × ℤ ↦ (q.1 + 1, q.2.1, q.2.2))
      (fun q : ℤ × ℤ × ℤ ↦ (q.1, q.2.1, q.2.2 + 1)) (fun _ ↦ rfl) hsolL
      (fun ⟨n, m, l⟩ ↦ by simpa [shiftN_apply, shiftL_apply] using hnl (n, m, l))
    let μ : ℤ × ℤ × ℤ → K := fun q ↦ w q * shiftN w q - x q - shiftN y q
    let κ : ℤ × ℤ × ℤ → K := fun q ↦ -unShiftN μ q
    have hκ : IsDiagConst κ := by
      rw [isDiagConst_iff]; constructor <;> funext ⟨n, m, l⟩
      · have hm := hμM (n - 1, m, l); dsimp only [κ, μ]
        simp only [shiftN_apply, shiftM_apply, unShiftN_apply, sub_add_cancel,
          add_sub_cancel_right] at hm ⊢
        exact neg_inj.mpr hm.symm
      · have hl := hμL (n - 1, m, l); dsimp only [κ, μ]
        simp only [shiftN_apply, shiftL_apply, unShiftN_apply, sub_add_cancel,
          add_sub_cancel_right] at hl ⊢
        exact neg_inj.mpr hl.symm
    refine ⟨κ, hκ, ?_⟩
    rw [lpBSQ3CompOn_iff] at h3nm h3nl h3ml; rw [lpBSQ3CompEv_iff]; intro ⟨n, m, l⟩
    have hκn : shiftN κ (n, m, l) = -μ (n, m, l) := by
      dsimp only [κ]; simp [shiftN_apply, unShiftN_apply]
    have hκd := isDiagConst_iff.mp hκ
    have hκm : shiftM κ (n, m, l) = shiftN κ (n, m, l) := by
      simpa [shiftN_apply, shiftM_apply] using congrFun hκd.1.symm (n, m, l)
    have hκl : shiftL κ (n, m, l) = shiftN κ (n, m, l) := by
      simpa [shiftN_apply, shiftL_apply] using congrFun hκd.2.symm (n, m, l)
    refine ⟨by rw [hκn]; dsimp only [μ, shiftN_apply]; ring, ?_, ?_,
      (h3nm _).2.2, (h3nl _).2.2, (h3ml _).2.2⟩
    · have h2M := hyM (n, m, l); rw [hκm, hκn]; dsimp only [μ]
      simp only [shiftN_apply, shiftM_apply] at h2M ⊢
      calc x (n, m, l) = w (n, m, l) * w (n + 1, m, l) - y (n + 1, m, l) -
              (w (n, m, l) * w (n + 1, m, l) - x (n, m, l) - y (n + 1, m, l)) := by ring
        _ = w (n, m, l) * w (n, m + 1, l) - y (n, m + 1, l) +
              -(w (n, m, l) * w (n + 1, m, l) - x (n, m, l) - y (n + 1, m, l)) := by
            linear_combination -h2M
    · have h2L := hyL (n, m, l); rw [hκl, hκn]; dsimp only [μ]
      simp only [shiftN_apply, shiftL_apply] at h2L ⊢
      calc x (n, m, l) = w (n, m, l) * w (n + 1, m, l) - y (n + 1, m, l) -
              (w (n, m, l) * w (n + 1, m, l) - x (n, m, l) - y (n + 1, m, l)) := by ring
        _ = w (n, m, l) * w (n, m, l + 1) - y (n, m, l + 1) +
              -(w (n, m, l) * w (n + 1, m, l) - x (n, m, l) - y (n + 1, m, l)) := by
            linear_combination -h2L
  · rintro ⟨κ, hκ, hev⟩
    rw [isDiagConst_iff] at hκ; rw [lpBSQ3CompEv_iff] at hev
    rw [lpBSQ3Comp3D_iff, lpBSQ3CompOn_iff, lpBSQ3CompOn_iff, lpBSQ3CompOn_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro ⟨n, m, l⟩
      have h00 := hev (n, m, l); have h01 := (hev (n, m + 1, l)).1
      have h10 := (hev (n + 1, m, l)).2.1
      have hκm : shiftM κ (n, m, l) = shiftN κ (n, m, l) := by
        simpa [shiftN_apply, shiftM_apply] using congrFun hκ.1.symm (n, m, l)
      simp only [shiftN_apply, shiftM_apply] at h00 h01 h10 hκm ⊢
      exact lpBSQ_3comp_of_ev_step (by simpa [shiftN_apply, shiftM_apply] using hnm (n, m, l))
        hκm h00.1 h00.2.1 h01 h10 h00.2.2.2.1
    · intro ⟨n, m, l⟩
      have h00 := hev (n, m, l); have h01 := (hev (n, m, l + 1)).1
      have h10 := (hev (n + 1, m, l)).2.2.1
      have hκl : shiftL κ (n, m, l) = shiftN κ (n, m, l) := by
        simpa [shiftN_apply, shiftL_apply] using congrFun hκ.2.symm (n, m, l)
      simp only [shiftN_apply, shiftL_apply] at h00 h01 h10 hκl ⊢
      exact lpBSQ_3comp_of_ev_step (by simpa [shiftN_apply, shiftL_apply] using hnl (n, m, l))
        hκl h00.1 h00.2.2.1 h01 h10 h00.2.2.2.2.1
    · intro ⟨n, m, l⟩
      have h00 := hev (n, m, l); have h01 := (hev (n, m, l + 1)).2.1
      have h10 := (hev (n, m + 1, l)).2.2.1
      have hκ00 : shiftL κ (n, m, l) = shiftM κ (n, m, l) := by
        have hm := (congrFun hκ.2.symm (n, m, l)).trans (congrFun hκ.1 (n, m, l))
        simpa [shiftM_apply, shiftL_apply] using hm
      simp only [shiftM_apply, shiftL_apply] at h00 h01 h10 hκ00 ⊢
      exact lpBSQ_3comp_of_ev_step (by simpa [shiftM_apply, shiftL_apply] using hml (n, m, l))
        hκ00 h00.2.1 h00.2.2.1 h01 h10 h00.2.2.2.2.2

/-- Reformulation of `lpBSQ3Comp3D_iff_exists_ev` using a single-variable function `φ (n + m + ℓ)`
via `isDiagConst_iff_exists`. -/
theorem lpBSQ3Comp3D_iff_exists_diagFun {w x y : ℤ × ℤ × ℤ → K} {α β γ : K}
    (hnm : ∀ q : ℤ × ℤ × ℤ, shiftM w q ≠ shiftN w q)
    (hnl : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftN w q)
    (hml : ∀ q : ℤ × ℤ × ℤ, shiftL w q ≠ shiftM w q) :
    LpBSQ3Comp3D w x y α β γ ↔
      ∃ φ : ℤ → K, LpBSQ3CompEv w x y (fun q ↦ φ (q.1 + q.2.1 + q.2.2)) α β γ := by
  rw [lpBSQ3Comp3D_iff_exists_ev hnm hnl hml]
  constructor
  · rintro ⟨κ, hκ, hev⟩
    obtain ⟨φ, hφ⟩ := (isDiagConst_iff_exists).mp hκ
    have hκeq : κ = fun q : ℤ × ℤ × ℤ ↦ φ (q.1 + q.2.1 + q.2.2) := by
      funext ⟨n, m, l⟩; exact hφ n m l
    exact ⟨φ, hκeq ▸ hev⟩
  · rintro ⟨φ, hev⟩
    refine ⟨fun q ↦ φ (q.1 + q.2.1 + q.2.2), ?_, hev⟩
    rw [isDiagConst_iff_exists]; exact ⟨φ, fun _ _ _ ↦ rfl⟩

private def errataW (q : ℤ × ℤ × ℤ) : ℚ :=
  (q.1 : ℚ) + 2 * (q.2.1 : ℚ) + 3 * (q.2.2 : ℚ)

private def errataX (q : ℤ × ℤ × ℤ) : ℚ :=
  errataW q ^ 2 / 2 + (3 / 2 : ℚ) * (q.2.1 : ℚ) + 4 * (q.2.2 : ℚ) - 25

private def errataY (q : ℤ × ℤ × ℤ) : ℚ :=
  errataW q ^ 2 / 2 - (3 / 2 : ℚ) * (q.2.1 : ℚ) - 4 * (q.2.2 : ℚ)

private lemma errataSol_lpBSQ3Comp3D :
    LpBSQ3Comp3D errataW errataX errataY (3 : ℚ) (2 : ℚ) (1 : ℚ) ∧
    (∀ q, shiftM errataW q ≠ shiftN errataW q) ∧
    (∀ q, shiftL errataW q ≠ shiftN errataW q) ∧
    (∀ q, shiftL errataW q ≠ shiftM errataW q) := by
  have hnm : ∀ q, shiftM errataW q ≠ shiftN errataW q := fun ⟨n, m, l⟩ h ↦ by
    simp only [shiftM_apply, shiftN_apply, errataW] at h; push_cast at h
    have h1 : (1 : ℚ) = 0 := by linear_combination h
    norm_num at h1
  have hnl : ∀ q, shiftL errataW q ≠ shiftN errataW q := fun ⟨n, m, l⟩ h ↦ by
    simp only [shiftL_apply, shiftN_apply, errataW] at h; push_cast at h
    have h1 : (2 : ℚ) = 0 := by linear_combination h
    norm_num at h1
  have hml : ∀ q, shiftL errataW q ≠ shiftM errataW q := fun ⟨n, m, l⟩ h ↦ by
    simp only [shiftL_apply, shiftM_apply, errataW] at h; push_cast at h
    have h1 : (1 : ℚ) = 0 := by linear_combination h
    norm_num at h1
  refine ⟨?_, hnm, hnl, hml⟩
  rw [lpBSQ3Comp3D_iff, lpBSQ3CompOn_iff, lpBSQ3CompOn_iff, lpBSQ3CompOn_iff]
  refine ⟨?_, ?_, ?_⟩ <;> intro ⟨n, m, l⟩ <;>
    simp only [shiftN_apply, shiftM_apply, shiftL_apply, errataX, errataY, errataW] <;>
    push_cast <;> refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Counterexample for literal `(3.12)`: on a concrete rational 3D solution `(w, x, y)` with
`κ ≡ 49 / 2`, the literal equations `w * wt - x - yt = κ` and `w * wh - x - yh = κ` hold
everywhere on `ℤ^3`, whereas `x = w * wt - yt + wt(κ)` fails at `(0, 0, 0)`. -/
theorem literal_3_12_counterexample :
    ∃ (w x y κ : ℤ × ℤ × ℤ → ℚ) (α β γ : ℚ),
      IsDiagConst κ ∧
      LpBSQ3Comp3D w x y α β γ ∧
      (∀ q, shiftM w q ≠ shiftN w q) ∧
      (∀ q, w q * shiftN w q - x q - shiftN y q = κ q ∧
        w q * shiftM w q - x q - shiftM y q = κ q) ∧
      x (0, 0, 0) ≠ w (0, 0, 0) * shiftN w (0, 0, 0) - shiftN y (0, 0, 0) + shiftN κ (0, 0, 0) := by
  let κ : ℤ × ℤ × ℤ → ℚ := fun _ ↦ (49 / 2 : ℚ)
  refine ⟨errataW, errataX, errataY, κ, 3, 2, 1, ?_, errataSol_lpBSQ3Comp3D.1,
    errataSol_lpBSQ3Comp3D.2.1, ?_, ?_⟩
  · rw [isDiagConst_iff]; exact ⟨by funext ⟨n, m, l⟩; simp [κ], by funext ⟨n, m, l⟩; simp [κ]⟩
  · intro ⟨n, m, l⟩
    simp only [shiftN_apply, shiftM_apply, errataX, errataY, errataW, κ]
    push_cast; constructor <;> ring
  · simp only [shiftN_apply, errataX, errataY, errataW, κ]; norm_num

/-- Counterexample for literal `(3.13)`: on a concrete rational 3D solution `(w, x, y)` with
`κ ≡ -49 / 2` satisfying the evolutionary system everywhere, the literal update `- wt(κ)` differs
from `y_{110}` and violates the shifted evolutionary relation, whereas `+ wh(wt(κ))` satisfies
both. -/
theorem literal_3_13_counterexample :
    ∃ (w x y κ : ℤ × ℤ × ℤ → ℚ) (α β γ : ℚ),
      IsDiagConst κ ∧
      LpBSQ3Comp3D w x y α β γ ∧
      LpBSQ3CompEv w x y κ α β γ ∧
      (∀ q, shiftM w q ≠ shiftN w q) ∧
      (let yth_lit :=
        (shiftN w (0, 0, 0) * shiftM x (0, 0, 0) - shiftM w (0, 0, 0) * shiftN x (0, 0, 0)) /
          (shiftM w (0, 0, 0) - shiftN w (0, 0, 0)) - shiftN κ (0, 0, 0)
       let yth_rep :=
        (lpBSQ3CompStep (w (0, 0, 0)) (shiftN w (0, 0, 0)) (shiftM w (0, 0, 0))
          (shiftN x (0, 0, 0)) (shiftM x (0, 0, 0)) (y (0, 0, 0))
          (shiftM (shiftN κ) (0, 0, 0)) α β).2.2
       yth_lit ≠ shiftN (shiftM y) (0, 0, 0) ∧
       shiftM x (0, 0, 0) ≠
         shiftM w (0, 0, 0) * shiftN (shiftM w) (0, 0, 0) - yth_lit +
           shiftM (shiftN κ) (0, 0, 0) ∧
       yth_rep = shiftN (shiftM y) (0, 0, 0) ∧
       shiftM x (0, 0, 0) =
         shiftM w (0, 0, 0) * shiftN (shiftM w) (0, 0, 0) - yth_rep +
           shiftM (shiftN κ) (0, 0, 0)) := by
  let κ : ℤ × ℤ × ℤ → ℚ := fun _ ↦ (-49 / 2 : ℚ)
  refine ⟨errataW, errataX, errataY, κ, 3, 2, 1, ?_, errataSol_lpBSQ3Comp3D.1, ?_,
    errataSol_lpBSQ3Comp3D.2.1, ?_⟩
  · rw [isDiagConst_iff]; exact ⟨by funext ⟨n, m, l⟩; simp [κ], by funext ⟨n, m, l⟩; simp [κ]⟩
  · rw [lpBSQ3CompEv_iff]
    intro ⟨n, m, l⟩
    simp only [shiftN_apply, shiftM_apply, shiftL_apply, errataX, errataY, errataW, κ]
    push_cast; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring
  · dsimp only
    simp only [lpBSQ3CompStep_snd_snd, shiftN_apply, shiftM_apply, errataX, errataY,
      errataW, κ]
    norm_num

/-- Non-constant `κ` counterexample for `(3.13)`: with `κ(n, m, ℓ) = n + m + ℓ`, both `- wt(κ)`
and `+ wt(κ)` violate the shifted evolutionary relation, whereas `+ wh(wt(κ))` satisfies it. -/
theorem literal_3_13_nonconst_counterexample :
    ∃ (w x κ : ℤ × ℤ × ℤ → ℚ),
      IsDiagConst κ ∧
      shiftM w (0, 0, 0) ≠ shiftN w (0, 0, 0) ∧
      (let wt := shiftN w (0, 0, 0)
       let wh := shiftM w (0, 0, 0)
       let xt := shiftN x (0, 0, 0)
       let xh := shiftM x (0, 0, 0)
       let wth := (xh - xt) / (wh - wt)
       let base := (wt * xh - wh * xt) / (wh - wt)
       xh ≠ wh * wth - (base - shiftN κ (0, 0, 0)) + shiftM (shiftN κ) (0, 0, 0) ∧
       xh ≠ wh * wth - (base + shiftN κ (0, 0, 0)) + shiftM (shiftN κ) (0, 0, 0) ∧
       xh = wh * wth - (base + shiftM (shiftN κ) (0, 0, 0)) + shiftM (shiftN κ) (0, 0, 0)) := by
  let w : ℤ × ℤ × ℤ → ℚ := fun q ↦ (q.2.1 : ℚ)
  let x : ℤ × ℤ × ℤ → ℚ := fun _ ↦ 0
  let κ : ℤ × ℤ × ℤ → ℚ := fun q ↦ (q.1 + q.2.1 + q.2.2 : ℚ)
  refine ⟨w, x, κ, ?_, ?_, ?_⟩
  · rw [isDiagConst_iff]
    constructor <;> funext ⟨n, m, l⟩ <;>
      simp only [shiftN_apply, shiftM_apply, shiftL_apply, κ] <;> push_cast <;> ring
  · simp only [shiftM_apply, shiftN_apply, w]; norm_num
  · dsimp only; simp only [shiftN_apply, shiftM_apply, w, x, κ]; norm_num

end ThreeComp

/-! ### 3D consistency around an elementary cube (Proposition 3.1) -/

section Consistency3D

variable {K : Type*} [Field K]

/-- First path `(1,0,0) → (1,1,1)` on the `(m, ℓ)` top face of an elementary cube. -/
def cubePathN (wt wth wtb xth xtb yt κ₃ β γ : K) : K × K × K :=
  lpBSQ3CompStep wt wth wtb xth xtb yt κ₃ β γ

/-- Second path `(0,1,0) → (1,1,1)` on the `(n, ℓ)` top face of an elementary cube. -/
def cubePathM (wh wth whb xth xhb yh κ₃ α γ : K) : K × K × K :=
  lpBSQ3CompStep wh wth whb xth xhb yh κ₃ α γ

/-- Third path `(0,0,1) → (1,1,1)` on the `(n, m)` top face of an elementary cube. -/
def cubePathL (wb wtb whb xtb xhb yb κ₃ α β : K) : K × K × K :=
  lpBSQ3CompStep wb wtb whb xtb xhb yb κ₃ α β

theorem cubePathN_def (wt wth wtb xth xtb yt κ₃ β γ : K) :
    cubePathN wt wth wtb xth xtb yt κ₃ β γ = lpBSQ3CompStep wt wth wtb xth xtb yt κ₃ β γ := by
  rfl

theorem cubePathM_def (wh wth whb xth xhb yh κ₃ α γ : K) :
    cubePathM wh wth whb xth xhb yh κ₃ α γ = lpBSQ3CompStep wh wth whb xth xhb yh κ₃ α γ := by
  rfl

theorem cubePathL_def (wb wtb whb xtb xhb yb κ₃ α β : K) :
    cubePathL wb wtb whb xtb xhb yb κ₃ α β = lpBSQ3CompStep wb wtb whb xtb xhb yb κ₃ α β := by
  rfl

private lemma cubePath_eq_target (w w1 w2 w3 x x1 x2 x3 y k1 k2 k3 a1 a2 a3 S : K)
    (h12 : w2 - w1 ≠ 0) (h13 : w3 - w1 ≠ 0) (hS : S ≠ 0)
    (hSdef : S = w1 * (x2 - x3) + w2 * (x3 - x1) + w3 * (x1 - x2)) :
    let th := lpBSQ3CompStep w w1 w2 x1 x2 y k2 a1 a2
    let tb := lpBSQ3CompStep w w1 w3 x1 x3 y k2 a1 a3
    lpBSQ3CompStep w1 th.1 tb.1 th.2.1 tb.2.1 (w * w1 - x + k1) k3 a2 a3 =
      (w + (a1 ^ 3 * (w3 - w2) + a2 ^ 3 * (w1 - w3) + a3 ^ 3 * (w2 - w1)) / S,
       x - k1 + (a1 ^ 3 * w1 * (w3 - w2) + a2 ^ 3 * w2 * (w1 - w3) +
         a3 ^ 3 * w3 * (w2 - w1)) / S,
       y + k3 + (a1 ^ 3 * (x3 - x2) + a2 ^ 3 * (x1 - x3) + a3 ^ 3 * (x2 - x1)) / S) := by
  dsimp only
  have hdiff : (x3 - x1) / (w3 - w1) - (x2 - x1) / (w2 - w1) = S / ((w3 - w1) * (w2 - w1)) := by
    rw [hSdef]; field_simp; ring
  have hdiv : S / ((w3 - w1) * (w2 - w1)) ≠ 0 := div_ne_zero hS (mul_ne_zero h13 h12)
  rw [lpBSQ3CompStep_def]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    · simp only [lpBSQ3CompStep_fst, lpBSQ3CompStep_snd_fst]
      rw [hdiff]
      field_simp
      rw [hSdef]
      ring

/-- 3D consistency of the three-component lpBSQ system around an elementary cube: the three paths
to `(w_{111}, x_{111}, y_{111})` coincide identically and all top-face denominators are nonzero. -/
theorem bsq3Comp_cube_consistency
    (w wt wh wb x xt xh xb y κ₁ κ₂ κ₃ α β γ : K)
    (hwh_wt : wh ≠ wt) (hwb_wt : wb ≠ wt) (hwb_wh : wb ≠ wh)
    (hS : wt * (xh - xb) + wh * (xb - xt) + wb * (xt - xh) ≠ 0) :
    let yt := w * wt - x + κ₁
    let yh := w * wh - x + κ₁
    let yb := w * wb - x + κ₁
    let th := lpBSQ3CompStep w wt wh xt xh y κ₂ α β
    let tb := lpBSQ3CompStep w wt wb xt xb y κ₂ α γ
    let hb := lpBSQ3CompStep w wh wb xh xb y κ₂ β γ
    let pN := cubePathN wt th.1 tb.1 th.2.1 tb.2.1 yt κ₃ β γ
    let pM := cubePathM wh th.1 hb.1 th.2.1 hb.2.1 yh κ₃ α γ
    let pL := cubePathL wb tb.1 hb.1 tb.2.1 hb.2.1 yb κ₃ α β
    let S := wt * (xh - xb) + wh * (xb - xt) + wb * (xt - xh)
    tb.1 ≠ th.1 ∧ hb.1 ≠ th.1 ∧ hb.1 ≠ tb.1 ∧
    pN = pM ∧ pM = pL ∧
    pN =
      (w + (α ^ 3 * (wb - wh) + β ^ 3 * (wt - wb) + γ ^ 3 * (wh - wt)) / S,
       x - κ₁ + (α ^ 3 * wt * (wb - wh) + β ^ 3 * wh * (wt - wb) + γ ^ 3 * wb * (wh - wt)) / S,
       y + κ₃ + (α ^ 3 * (xb - xh) + β ^ 3 * (xt - xb) + γ ^ 3 * (xh - xt)) / S) := by
  have h12 : wh - wt ≠ 0 := sub_ne_zero.mpr hwh_wt
  have h13 : wb - wt ≠ 0 := sub_ne_zero.mpr hwb_wt
  have h23 : wb - wh ≠ 0 := sub_ne_zero.mpr hwb_wh
  dsimp only
  set S := wt * (xh - xb) + wh * (xb - xt) + wb * (xt - xh)
  set wth := (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).1
  set wtb := (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).1
  set whb := (lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).1
  have hw_tb_th : wtb - wth = S / ((wb - wt) * (wh - wt)) := by
    dsimp only [wtb, wth, S]; simp only [lpBSQ3CompStep_fst]; field_simp; ring
  have hw_hb_th : whb - wth = S / ((wb - wh) * (wh - wt)) := by
    dsimp only [whb, wth, S]; simp only [lpBSQ3CompStep_fst]; field_simp; ring
  have hw_hb_tb : whb - wtb = S / ((wb - wh) * (wb - wt)) := by
    dsimp only [whb, wtb, S]; simp only [lpBSQ3CompStep_fst]; field_simp; ring
  have hne_tb_th : wtb - wth ≠ 0 := hw_tb_th ▸ div_ne_zero hS (mul_ne_zero h13 h12)
  have hne_hb_th : whb - wth ≠ 0 := hw_hb_th ▸ div_ne_zero hS (mul_ne_zero h23 h12)
  have hne_hb_tb : whb - wtb ≠ 0 := hw_hb_tb ▸ div_ne_zero hS (mul_ne_zero h23 h13)
  have hswap12 : lpBSQ3CompStep w wh wt xh xt y κ₂ β α = lpBSQ3CompStep w wt wh xt xh y κ₂ α β := by
    simp only [lpBSQ3CompStep_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> · field_simp; ring
  have hswap13 : lpBSQ3CompStep w wb wt xb xt y κ₂ γ α = lpBSQ3CompStep w wt wb xt xb y κ₂ α γ := by
    simp only [lpBSQ3CompStep_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> · field_simp; ring
  have hswap23 : lpBSQ3CompStep w wb wh xb xh y κ₂ γ β = lpBSQ3CompStep w wh wb xh xb y κ₂ β γ := by
    simp only [lpBSQ3CompStep_def]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> · field_simp; ring
  have hpN : cubePathN wt wth wtb (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).2.1
      (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).2.1 (w * wt - x + κ₁) κ₃ β γ =
      (w + (α ^ 3 * (wb - wh) + β ^ 3 * (wt - wb) + γ ^ 3 * (wh - wt)) / S,
       x - κ₁ + (α ^ 3 * wt * (wb - wh) + β ^ 3 * wh * (wt - wb) + γ ^ 3 * wb * (wh - wt)) / S,
       y + κ₃ + (α ^ 3 * (xb - xh) + β ^ 3 * (xt - xb) + γ ^ 3 * (xh - xt)) / S) :=
    cubePath_eq_target w wt wh wb x xt xh xb y κ₁ κ₂ κ₃ α β γ S h12 h13 hS rfl
  have hpM : cubePathM wh wth whb (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).2.1
      (lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).2.1 (w * wh - x + κ₁) κ₃ α γ =
      (w + (α ^ 3 * (wb - wh) + β ^ 3 * (wt - wb) + γ ^ 3 * (wh - wt)) / S,
       x - κ₁ + (α ^ 3 * wt * (wb - wh) + β ^ 3 * wh * (wt - wb) + γ ^ 3 * wb * (wh - wt)) / S,
       y + κ₃ + (α ^ 3 * (xb - xh) + β ^ 3 * (xt - xb) + γ ^ 3 * (xh - xt)) / S) := by
    have hM := cubePath_eq_target w wh wt wb x xh xt xb y κ₁ κ₂ κ₃ β α γ (-S)
      (sub_ne_zero.mpr hwh_wt.symm) h23 (neg_ne_zero.mpr hS) (by dsimp only [S]; ring)
    rw [hswap12] at hM
    refine hM.trans (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      · field_simp [hS]; ring
  have hpL : cubePathL wb wtb whb (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).2.1
      (lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).2.1 (w * wb - x + κ₁) κ₃ α β =
      (w + (α ^ 3 * (wb - wh) + β ^ 3 * (wt - wb) + γ ^ 3 * (wh - wt)) / S,
       x - κ₁ + (α ^ 3 * wt * (wb - wh) + β ^ 3 * wh * (wt - wb) + γ ^ 3 * wb * (wh - wt)) / S,
       y + κ₃ + (α ^ 3 * (xb - xh) + β ^ 3 * (xt - xb) + γ ^ 3 * (xh - xt)) / S) := by
    have hL := cubePath_eq_target w wb wt wh x xb xt xh y κ₁ κ₂ κ₃ γ α β S
      (sub_ne_zero.mpr hwb_wt.symm) (sub_ne_zero.mpr hwb_wh.symm) hS (by dsimp only [S]; ring)
    rw [hswap13, hswap23] at hL
    refine hL.trans (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      · field_simp [hS]; ring
  exact ⟨sub_ne_zero.mp hne_tb_th, sub_ne_zero.mp hne_hb_th, sub_ne_zero.mp hne_hb_tb,
    hpN.trans hpM.symm, hpM.trans hpL.symm, hpN⟩

/-- Rational non-vacuity witness for `bsq3Comp_cube_consistency` (`Proposition 3.1`). -/
theorem bsq3Comp_cube_nonvacuous :
    ∃ (w wt wh wb x xt xh xb y κ₁ κ₂ κ₃ α β γ : ℚ),
      wh ≠ wt ∧ wb ≠ wt ∧ wb ≠ wh ∧
      wt * (xh - xb) + wh * (xb - xt) + wb * (xt - xh) ≠ 0 ∧
      (let th := lpBSQ3CompStep w wt wh xt xh y κ₂ α β
       let tb := lpBSQ3CompStep w wt wb xt xb y κ₂ α γ
       let hb := lpBSQ3CompStep w wh wb xh xb y κ₂ β γ
       let yt := w * wt - x + κ₁; let yh := w * wh - x + κ₁; let yb := w * wb - x + κ₁
       tb.1 ≠ th.1 ∧ hb.1 ≠ th.1 ∧ hb.1 ≠ tb.1 ∧
       cubePathN wt th.1 tb.1 th.2.1 tb.2.1 yt κ₃ β γ =
         cubePathM wh th.1 hb.1 th.2.1 hb.2.1 yh κ₃ α γ ∧
       cubePathM wh th.1 hb.1 th.2.1 hb.2.1 yh κ₃ α γ =
         cubePathL wb tb.1 hb.1 tb.2.1 hb.2.1 yb κ₃ α β) := by
  have hcons := bsq3Comp_cube_consistency (0 : ℚ) 1 2 3 0 0 1 4 0 1 1 1 1 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨0, 1, 2, 3, 0, 0, 1, 4, 0, 1, 1, 1, 1, 2, 3,
    by norm_num, by norm_num, by norm_num, by norm_num,
    hcons.1, hcons.2.1, hcons.2.2.1, hcons.2.2.2.1, hcons.2.2.2.2.1⟩

/-- Given initial cube values `(w, wt, wh, wb, x, xt, xh, xb, y, yt, yh, yb)` satisfying `(3.7b)` on
the three base faces, the computed face updates and `(1, 1, 1)` vertex satisfy all six faces of the
three-component lpBSQ system. -/
theorem bsq3Comp_cube_all_faces
    (w wt wh wb x xt xh xb y yt yh yb κ₂ κ₃ α β γ : K)
    (hwh_wt : wh ≠ wt) (hwb_wt : wb ≠ wt) (hwb_wh : wb ≠ wh)
    (hy_nm : w = (yh - yt) / (wh - wt))
    (hy_nl : w = (yb - yt) / (wb - wt))
    (hy_ml : w = (yb - yh) / (wb - wh))
    (hS : wt * (xh - xb) + wh * (xb - xt) + wb * (xt - xh) ≠ 0) :
    let th := lpBSQ3CompStep w wt wh xt xh y κ₂ α β
    let tb := lpBSQ3CompStep w wt wb xt xb y κ₂ α γ
    let hb := lpBSQ3CompStep w wh wb xh xb y κ₂ β γ
    let cN := cubePathN wt th.1 tb.1 th.2.1 tb.2.1 yt κ₃ β γ
    let cM := cubePathM wh th.1 hb.1 th.2.1 hb.2.1 yh κ₃ α γ
    let cL := cubePathL wb tb.1 hb.1 tb.2.1 hb.2.1 yb κ₃ α β
    cN = cM ∧ cM = cL ∧
    (th.1 = (xh - xt) / (wh - wt) ∧ w = (yh - yt) / (wh - wt) ∧
      th.2.1 = w * th.1 - y + (β ^ 3 - α ^ 3) / (wh - wt)) ∧
    (tb.1 = (xb - xt) / (wb - wt) ∧ w = (yb - yt) / (wb - wt) ∧
      tb.2.1 = w * tb.1 - y + (γ ^ 3 - α ^ 3) / (wb - wt)) ∧
    (hb.1 = (xb - xh) / (wb - wh) ∧ w = (yb - yh) / (wb - wh) ∧
      hb.2.1 = w * hb.1 - y + (γ ^ 3 - β ^ 3) / (wb - wh)) ∧
    (cN.1 = (tb.2.1 - th.2.1) / (tb.1 - th.1) ∧ wt = (tb.2.2 - th.2.2) / (tb.1 - th.1) ∧
      cN.2.1 = wt * cN.1 - yt + (γ ^ 3 - β ^ 3) / (tb.1 - th.1)) ∧
    (cN.1 = (hb.2.1 - th.2.1) / (hb.1 - th.1) ∧ wh = (hb.2.2 - th.2.2) / (hb.1 - th.1) ∧
      cN.2.1 = wh * cN.1 - yh + (γ ^ 3 - α ^ 3) / (hb.1 - th.1)) ∧
    (cN.1 = (hb.2.1 - tb.2.1) / (hb.1 - tb.1) ∧ wb = (hb.2.2 - tb.2.2) / (hb.1 - tb.1) ∧
      cN.2.1 = wb * cN.1 - yb + (β ^ 3 - α ^ 3) / (hb.1 - tb.1)) := by
  have h12 : wh - wt ≠ 0 := sub_ne_zero.mpr hwh_wt
  have h13 : wb - wt ≠ 0 := sub_ne_zero.mpr hwb_wt
  let κ₁ : K := yt - w * wt + x
  have hyt : yt = w * wt - x + κ₁ := by dsimp only [κ₁]; ring
  have hyh : yh = w * wh - x + κ₁ := by
    have hdiff : yh - yt = w * (wh - wt) := ((eq_div_iff h12).mp hy_nm).symm
    linear_combination hdiff + hyt
  have hyb : yb = w * wb - x + κ₁ := by
    have hdiff : yb - yt = w * (wb - wt) := ((eq_div_iff h13).mp hy_nl).symm
    linear_combination hdiff + hyt
  have hcons := bsq3Comp_cube_consistency w wt wh wb x xt xh xb y κ₁ κ₂ κ₃ α β γ
    hwh_wt hwb_wt hwb_wh hS
  dsimp only at hcons ⊢
  rw [← hyt, ← hyh, ← hyb] at hcons
  rcases hcons with ⟨htb_th, hhb_th, hhb_tb, hcNM, hcML, _⟩
  have hsp1 := lpBSQ3CompStep_spec (w := w) (w₁ := wt) (w₂ := wh) (x₁ := xt) (x₂ := xh)
    (y := y) (κ' := κ₂) (α₁ := α) (α₂ := β) hwh_wt
  have hsp2 := lpBSQ3CompStep_spec (w := w) (w₁ := wt) (w₂ := wb) (x₁ := xt) (x₂ := xb)
    (y := y) (κ' := κ₂) (α₁ := α) (α₂ := γ) hwb_wt
  have hsp3 := lpBSQ3CompStep_spec (w := w) (w₁ := wh) (w₂ := wb) (x₁ := xh) (x₂ := xb)
    (y := y) (κ' := κ₂) (α₁ := β) (α₂ := γ) hwb_wh
  have hspN := lpBSQ3CompStep_spec (w := wt)
    (w₁ := (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).1)
    (w₂ := (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).1)
    (x₁ := (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).2.1)
    (x₂ := (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).2.1)
    (y := yt) (κ' := κ₃) (α₁ := β) (α₂ := γ) htb_th
  have hspM := lpBSQ3CompStep_spec (w := wh)
    (w₁ := (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).1)
    (w₂ := (lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).1)
    (x₁ := (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).2.1)
    (x₂ := (lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).2.1)
    (y := yh) (κ' := κ₃) (α₁ := α) (α₂ := γ) hhb_th
  have hspL := lpBSQ3CompStep_spec (w := wb)
    (w₁ := (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).1)
    (w₂ := (lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).1)
    (x₁ := (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).2.1)
    (x₂ := (lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).2.1)
    (y := yb) (κ' := κ₃) (α₁ := α) (α₂ := β) hhb_tb
  have htopN_y :
      wt = ((lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).2.2 -
          (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).2.2) /
        ((lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).1 -
          (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).1) := by
    rw [eq_div_iff (sub_ne_zero.mpr htb_th)]
    simp only [lpBSQ3CompStep_fst, lpBSQ3CompStep_snd_snd]; field_simp; ring
  have htopM_y :
      wh = ((lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).2.2 -
          (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).2.2) /
        ((lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).1 -
          (lpBSQ3CompStep w wt wh xt xh y κ₂ α β).1) := by
    rw [eq_div_iff (sub_ne_zero.mpr hhb_th)]
    simp only [lpBSQ3CompStep_fst, lpBSQ3CompStep_snd_snd]; field_simp; ring
  have htopL_y :
      wb = ((lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).2.2 -
          (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).2.2) /
        ((lpBSQ3CompStep w wh wb xh xb y κ₂ β γ).1 -
          (lpBSQ3CompStep w wt wb xt xb y κ₂ α γ).1) := by
    rw [eq_div_iff (sub_ne_zero.mpr hhb_tb)]
    simp only [lpBSQ3CompStep_fst, lpBSQ3CompStep_snd_snd]; field_simp; ring
  refine ⟨hcNM, hcML, ⟨hsp1.1, hy_nm, hsp1.2.1⟩, ⟨hsp2.1, hy_nl, hsp2.2.1⟩,
    ⟨hsp3.1, hy_ml, hsp3.2.1⟩, ⟨hspN.1, htopN_y, hspN.2.1⟩, ?_, ?_⟩
  · rw [hcNM]; exact ⟨hspM.1, htopM_y, hspM.2.1⟩
  · rw [hcNM, hcML]; exact ⟨hspL.1, htopL_y, hspL.2.1⟩

end Consistency3D

end Papers.arxiv_2601_05565
