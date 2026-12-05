module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Eugene Dumitrescu, Chao Yang,
   "Sampling two-dimensional isometric tensor network states", arXiv:2602.02245,
   https://arxiv.org/abs/2602.02245, DOI: https://doi.org/10.1016/j.jocs.2026.102939. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Linear Algebra, Perturbation, and Top-K Foundations

Foundational linear-algebraic and probabilistic constructions used throughout the formalization
of *Sampling two-dimensional isometric tensor network states* (`arXiv:2602.02245`):

- **Thin QR and thin LQ decompositions** for arbitrary finite complex matrices
  (`ThinQR`, `ThinLQ`, `thinQR`, `thinLQ`), constructed via sequential orthogonal projection
  so that `Qᴴ * Q = 1` (resp. `Q * Qᴴ = 1`), `R` is upper triangular (resp. `L` is lower
  triangular), `Q * R = M` (resp. `L * Q = M`), and the intermediate rank satisfies
  `rank ≤ min m n`.
- **Frobenius-norm and Born-probability perturbation bounds** corresponding to §3.2
  (`main.tex`, lines 638–647), proving exact pointwise,
  $\ell_1$, and statistical-distance bounds showing linear error propagation
  `|T_χ|² = |T|² + O(ε)` when `‖T_χ - T‖ ≤ ε`.
- **Deterministic top-$K$ selection** (`topKList`, `topKFun`) over finite domains with
  optimality, distinctness, and exact full-support recovery when `|{x | 0 < f x}| ≤ K`.
-/

public section

namespace Papers.arxiv_2602_02245

open Matrix Finset

/-! ### Thin QR and Thin LQ Decompositions -/

/-- A rank-revealing thin QR factorization `M = Q * R` of a complex matrix `M : Matrix α (Fin n) ℂ`,
where `Q` has orthonormal columns (`Qᴴ * Q = 1`), `R` is upper triangular, and
`rank ≤ min (Fintype.card α) n`. -/
structure ThinQR {α : Type*} [Fintype α] {n : ℕ} (M : Matrix α (Fin n) ℂ) where
  /-- The intermediate factorization rank. -/
  rank : ℕ
  /-- The column-isometric factor `Q`. -/
  Q : Matrix α (Fin rank) ℂ
  /-- The upper-triangular factor `R`. -/
  R : Matrix (Fin rank) (Fin n) ℂ
  /-- The rank does not exceed the number of rows. -/
  rank_le_rows : rank ≤ Fintype.card α
  /-- The rank does not exceed the number of columns. -/
  rank_le_cols : rank ≤ n
  /-- Column-isometry property `Qᴴ * Q = 1`. -/
  isometry : Qᴴ * Q = 1
  /-- Upper-triangularity of `R`. -/
  upper : ∀ (i : Fin rank) (j : Fin n), j.val < i.val → R i j = 0
  /-- Factorization identity `Q * R = M`. -/
  eq_mul : Q * R = M

/-- A rank-revealing thin LQ factorization `M = L * Q` of a complex matrix `M : Matrix (Fin m) β ℂ`,
where `L` is lower triangular, `Q` has orthonormal rows (`Q * Qᴴ = 1`), and
`rank ≤ min m (Fintype.card β)`. -/
structure ThinLQ {m : ℕ} {β : Type*} [Fintype β] (M : Matrix (Fin m) β ℂ) where
  /-- The intermediate factorization rank. -/
  rank : ℕ
  /-- The lower-triangular factor `L`. -/
  L : Matrix (Fin m) (Fin rank) ℂ
  /-- The row-isometric factor `Q`. -/
  Q : Matrix (Fin rank) β ℂ
  /-- The rank does not exceed the number of rows. -/
  rank_le_rows : rank ≤ m
  /-- The rank does not exceed the number of columns. -/
  rank_le_cols : rank ≤ Fintype.card β
  /-- Row-isometry property `Q * Qᴴ = 1`. -/
  isometry : Q * Qᴴ = 1
  /-- Lower-triangularity of `L`. -/
  lower : ∀ (i : Fin m) (j : Fin rank), i.val < j.val → L i j = 0
  /-- Factorization identity `L * Q = M`. -/
  eq_mul : L * Q = M

private lemma rank_le_card_of_isometry {α : Type*} [Fintype α] {r : ℕ}
    (Q : Matrix α (Fin r) ℂ) (hQ : Qᴴ * Q = 1) : r ≤ Fintype.card α := by
  let cols : Fin r → EuclideanSpace ℂ α := fun j ↦ WithLp.toLp 2 (fun a ↦ Q a j)
  have hortho : Orthonormal ℂ cols := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij := congr_fun (congr_fun hQ i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hij
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simpa [cols, Pi.star_apply, mul_comm, eq_comm] using hij
  have hli := hortho.linearIndependent
  have hle := hli.fintype_card_le_finrank
  simpa [finrank_euclideanSpace] using hle

private lemma sum_star_mul_self_eq_norm_sq {α : Type*} [Fintype α] (u : α → ℂ) :
    ∑ a : α, star (u a) * u a = ((∑ a : α, ‖u a‖ ^ 2 : ℝ) : ℂ) := by
  push_cast
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Every finite complex matrix `M : Matrix α (Fin n) ℂ` admits a rank-revealing thin QR
decomposition `M = Q * R` with `Qᴴ * Q = 1` and upper-triangular `R`. -/
theorem exists_thin_qr {α : Type*} [Fintype α] :
    ∀ {n : ℕ} (M : Matrix α (Fin n) ℂ), Nonempty (ThinQR M)
  | 0, M => by
    refine ⟨⟨0, Matrix.of fun _ i ↦ i.elim0, Matrix.of fun i _ ↦ i.elim0,
      Nat.zero_le _, Nat.le_refl 0, ?_, ?_, ?_⟩⟩
    · ext i; exact i.elim0
    · intro i; exact i.elim0
    · ext a j; exact j.elim0
  | n + 1, M => by
    classical
    let M' : Matrix α (Fin n) ℂ := Matrix.of fun a j ↦ M a j.castSucc
    obtain ⟨qr⟩ := exists_thin_qr M'
    let r := qr.rank
    let Q := qr.Q
    let R := qr.R
    let v : α → ℂ := fun a ↦ M a (Fin.last n)
    let c : Fin r → ℂ := fun i ↦ ∑ a : α, star (Q a i) * v a
    let u : α → ℂ := fun a ↦ v a - ∑ i : Fin r, Q a i * c i
    have hQu : ∀ k : Fin r, ∑ a : α, star (Q a k) * u a = 0 := by
      intro k
      calc
        ∑ a : α, star (Q a k) * u a
            = ∑ a : α, (star (Q a k) * v a - ∑ i : Fin r, (star (Q a k) * Q a i) * c i) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              simp [u, mul_sub, Finset.mul_sum, mul_assoc]
        _ = c k - ∑ i : Fin r, (∑ a : α, star (Q a k) * Q a i) * c i := by
              rw [Finset.sum_sub_distrib, Finset.sum_comm]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_mul]
        _ = c k - ∑ i : Fin r, ((Qᴴ * Q) k i) * c i := rfl
        _ = 0 := by
              have hQiso : Qᴴ * Q = 1 := qr.isometry
              simp [hQiso, Matrix.one_apply]
    by_cases hu : ∀ a, u a = 0
    · let R' : Matrix (Fin r) (Fin (n + 1)) ℂ :=
        Matrix.of fun i j ↦ Fin.lastCases (c i) (fun j' ↦ R i j') j
      refine ⟨⟨r, Q, R', qr.rank_le_rows, Nat.le_succ_of_le qr.rank_le_cols,
        qr.isometry, ?_, ?_⟩⟩
      · intro i j hji
        revert hji
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · intro hlt
          have hi : i.val < n := lt_of_lt_of_le i.isLt qr.rank_le_cols
          exact absurd hlt (not_lt_of_ge (le_of_lt hi))
        · intro hlt
          simpa [R'] using qr.upper i j' hlt
      · ext a j
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Matrix.mul_apply, R', Matrix.of_apply, Fin.lastCases_last]
          have hva := hu a
          simp only [u, sub_eq_zero] at hva
          exact hva.symm
        · have hmul := congr_fun (congr_fun qr.eq_mul a) j'
          simpa [Matrix.mul_apply, R', M'] using hmul
    · push Not at hu
      obtain ⟨a₀, ha₀⟩ := hu
      let s : ℝ := ∑ a : α, ‖u a‖ ^ 2
      have hs_pos : 0 < s := by
        refine Finset.sum_pos' (fun a _ ↦ by positivity) ⟨a₀, Finset.mem_univ a₀, ?_⟩
        exact sq_pos_of_pos (norm_pos_iff.mpr ha₀)
      let nu : ℝ := Real.sqrt s
      have hnu_pos : 0 < nu := Real.sqrt_pos.mpr hs_pos
      have hnu_ne : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hnu_pos)
      let qnew : α → ℂ := fun a ↦ ((nu : ℂ)⁻¹) * u a
      let Q' : Matrix α (Fin (r + 1)) ℂ :=
        Matrix.of fun a i ↦ Fin.lastCases (qnew a) (fun i' ↦ Q a i') i
      let R' : Matrix (Fin (r + 1)) (Fin (n + 1)) ℂ :=
        Matrix.of fun i j ↦
          Fin.lastCases
            (Fin.lastCases (nu : ℂ) (fun _ ↦ 0) j)
            (fun i' ↦ Fin.lastCases (c i') (fun j' ↦ R i' j') j)
            i
      have hQ'_iso : Q'ᴴ * Q' = 1 := by
        ext i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q', Matrix.of_apply,
            Fin.lastCases_last, Matrix.one_apply_eq, qnew, star_mul']
          calc
            ∑ a : α, star (nu : ℂ)⁻¹ * star (u a) * ((nu : ℂ)⁻¹ * u a)
                = ((nu : ℂ)⁻¹ * (nu : ℂ)⁻¹) * ∑ a : α, star (u a) * u a := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
                  ring
            _ = ((nu : ℂ)⁻¹ * (nu : ℂ)⁻¹) * (s : ℂ) := by
                  rw [sum_star_mul_self_eq_norm_sq]
            _ = 1 := by
                  have hsq : (nu : ℂ) * (nu : ℂ) = (s : ℂ) := by
                    exact_mod_cast Real.mul_self_sqrt (le_of_lt hs_pos)
                  rw [← hsq]
                  field_simp [hnu_ne]
        · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q', Matrix.of_apply,
            Fin.lastCases_last, Fin.lastCases_castSucc, qnew]
          have hne : Fin.last r ≠ j'.castSucc := Fin.ne_of_gt j'.isLt
          rw [Matrix.one_apply_ne hne]
          have hstar : ∑ a : α, star (u a) * Q a j' = 0 := by
            have h := congr_arg star (hQu j')
            simpa [map_sum, star_mul', mul_comm] using h
          calc
            ∑ a : α, star ((nu : ℂ)⁻¹ * u a) * Q a j'
                = star (nu : ℂ)⁻¹ * ∑ a : α, star (u a) * Q a j' := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  rw [star_mul']
                  ring
            _ = 0 := by rw [hstar, mul_zero]
        · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Q', Matrix.of_apply,
            Fin.lastCases_last, Fin.lastCases_castSucc, qnew]
          have hne : i'.castSucc ≠ Fin.last r := Fin.ne_of_lt i'.isLt
          rw [Matrix.one_apply_ne hne]
          calc
            ∑ a : α, star (Q a i') * ((nu : ℂ)⁻¹ * u a)
                = (nu : ℂ)⁻¹ * ∑ a : α, star (Q a i') * u a := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ ↦ ?_
                  ring
            _ = 0 := by rw [hQu i', mul_zero]
        · have hij := congr_fun (congr_fun qr.isometry i') j'
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Q', Matrix.one_apply] using hij
      refine ⟨⟨r + 1, Q', R', rank_le_card_of_isometry Q' hQ'_iso,
        Nat.succ_le_succ qr.rank_le_cols, hQ'_iso, ?_, ?_⟩⟩
      · intro i j hji
        revert hji
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro hlt'
            exact absurd hlt' (not_lt_of_ge qr.rank_le_cols)
          · intro _
            simp [R']
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro hlt'
            have hi' : i'.val < n := lt_of_lt_of_le i'.isLt qr.rank_le_cols
            exact absurd hlt' (not_lt_of_ge (le_of_lt hi'))
          · intro hlt'
            simpa [R'] using qr.upper i' j' hlt'
      · ext a j
        rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Q', R', Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last, qnew]
          have hcancel : (nu : ℂ)⁻¹ * u a * (nu : ℂ) = u a := by
            field_simp [hnu_ne]
          rw [hcancel]
          simp [u, v]
        · have hmul := congr_fun (congr_fun qr.eq_mul a) j'
          simpa [Matrix.mul_apply, Q', R', M'] using hmul

/-- Noncomputable canonical thin QR factorization of a finite complex matrix `M`. -/
noncomputable def thinQR {α : Type*} [Fintype α] {n : ℕ} (M : Matrix α (Fin n) ℂ) : ThinQR M :=
  Classical.choice (exists_thin_qr M)

/-- Every finite complex matrix `M : Matrix (Fin m) β ℂ` admits a rank-revealing thin LQ
decomposition `M = L * Q` with lower-triangular `L` and row-isometric `Q` (`Q * Qᴴ = 1`). -/
theorem exists_thin_lq {m : ℕ} {β : Type*} [Fintype β] (M : Matrix (Fin m) β ℂ) :
    Nonempty (ThinLQ M) := by
  obtain ⟨qr⟩ := exists_thin_qr Mᴴ
  refine ⟨⟨qr.rank, qr.Rᴴ, qr.Qᴴ, qr.rank_le_cols, qr.rank_le_rows, ?_, ?_, ?_⟩⟩
  · simpa [Matrix.conjTranspose_conjTranspose] using qr.isometry
  · intro i j hij
    simp only [Matrix.conjTranspose_apply, qr.upper j i hij, star_zero]
  · calc
      qr.Rᴴ * qr.Qᴴ = (qr.Q * qr.R)ᴴ := (Matrix.conjTranspose_mul qr.Q qr.R).symm
      _ = Mᴴᴴ := by rw [qr.eq_mul]
      _ = M := Matrix.conjTranspose_conjTranspose M

/-- Noncomputable canonical thin LQ factorization of a finite complex matrix `M`. -/
noncomputable def thinLQ {m : ℕ} {β : Type*} [Fintype β] (M : Matrix (Fin m) β ℂ) : ThinLQ M :=
  Classical.choice (exists_thin_lq M)

/-! ### Born-Probability and Frobenius-Norm Perturbation Bounds (§3.2) -/

/-- Exact $\ell_1$ perturbation bound for Born probabilities: for any two state vectors
`T, T' : EuclideanSpace ℂ ι`, the $\ell_1$ difference of their squared moduli is bounded by
`‖T' - T‖ * (‖T'‖ + ‖T‖)`. -/
theorem bornProb_l1_sub_le {ι : Type*} [Fintype ι] (T T' : EuclideanSpace ℂ ι) :
    ∑ σ : ι, |‖T'.ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2| ≤ ‖T' - T‖ * (‖T'‖ + ‖T‖) := by
  have hpoint : ∀ σ : ι,
      |‖T'.ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2| ≤ ‖(T' - T).ofLp σ‖ * (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) := by
    intro σ
    have hfac : ‖T'.ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2 =
        (‖T'.ofLp σ‖ - ‖T.ofLp σ‖) * (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) := by ring
    have hnn : 0 ≤ ‖T'.ofLp σ‖ + ‖T.ofLp σ‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [hfac, abs_mul, abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le (T'.ofLp σ) (T.ofLp σ)) hnn
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
    (fun σ ↦ ‖(T' - T).ofLp σ‖) (fun σ ↦ ‖T'.ofLp σ‖ + ‖T.ofLp σ‖)
  have h1 : Real.sqrt (∑ σ : ι, ‖(T' - T).ofLp σ‖ ^ 2) = ‖T' - T‖ := by
    rw [← EuclideanSpace.norm_sq_eq, Real.sqrt_sq (norm_nonneg _)]
  have h2 : Real.sqrt (∑ σ : ι, (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) ^ 2) ≤ ‖T'‖ + ‖T‖ := by
    have hsq : ∑ σ : ι, (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) ^ 2 ≤ (‖T'‖ + ‖T‖) ^ 2 := by
      have hexp : ∑ σ : ι, (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) ^ 2 =
          ‖T'‖ ^ 2 + 2 * (∑ σ : ι, ‖T'.ofLp σ‖ * ‖T.ofLp σ‖) + ‖T‖ ^ 2 := by
        calc
          ∑ σ : ι, (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) ^ 2
              = ∑ σ : ι, (‖T'.ofLp σ‖ ^ 2 + 2 * (‖T'.ofLp σ‖ * ‖T.ofLp σ‖) + ‖T.ofLp σ‖ ^ 2) := by
                refine Finset.sum_congr rfl fun σ _ ↦ by ring
          _ = (∑ σ : ι, ‖T'.ofLp σ‖ ^ 2) + 2 * (∑ σ : ι, ‖T'.ofLp σ‖ * ‖T.ofLp σ‖) +
                (∑ σ : ι, ‖T.ofLp σ‖ ^ 2) := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum]
          _ = ‖T'‖ ^ 2 + 2 * (∑ σ : ι, ‖T'.ofLp σ‖ * ‖T.ofLp σ‖) + ‖T‖ ^ 2 := by
                rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hcross : ∑ σ : ι, ‖T'.ofLp σ‖ * ‖T.ofLp σ‖ ≤ ‖T'‖ * ‖T‖ := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset ι)
          (fun σ ↦ ‖T'.ofLp σ‖) (fun σ ↦ ‖T.ofLp σ‖)
        rwa [← EuclideanSpace.norm_sq_eq, ← EuclideanSpace.norm_sq_eq,
          Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
      rw [hexp]
      nlinarith
    calc
      Real.sqrt (∑ σ : ι, (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) ^ 2)
          ≤ Real.sqrt ((‖T'‖ + ‖T‖) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = ‖T'‖ + ‖T‖ := Real.sqrt_sq (by positivity)
  calc
    ∑ σ : ι, |‖T'.ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2|
        ≤ ∑ σ : ι, ‖(T' - T).ofLp σ‖ * (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) :=
          Finset.sum_le_sum fun σ _ ↦ hpoint σ
    _ ≤ Real.sqrt (∑ σ : ι, ‖(T' - T).ofLp σ‖ ^ 2) *
          Real.sqrt (∑ σ : ι, (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) ^ 2) := hcs
    _ = ‖T' - T‖ * Real.sqrt (∑ σ : ι, (‖T'.ofLp σ‖ + ‖T.ofLp σ‖) ^ 2) := by rw [h1]
    _ ≤ ‖T' - T‖ * (‖T'‖ + ‖T‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)

/-- For two unit state vectors `T, T'`, the $\ell_1$ difference of their Born distributions is at
most `2 * ‖T' - T‖`. -/
theorem bornProb_l1_sub_le_of_unit {ι : Type*} [Fintype ι] {T T' : EuclideanSpace ℂ ι}
    (hT : ‖T‖ = 1) (hT' : ‖T'‖ = 1) :
    ∑ σ : ι, |‖T'.ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2| ≤ 2 * ‖T' - T‖ := by
  have h := bornProb_l1_sub_le T T'
  rw [hT, hT'] at h
  linarith

/-- Linear error propagation in §3.2 (`main.tex`, line 644):
if `‖T‖ = 1` and `‖T' - T‖ ≤ ε`, then the $\ell_1$ Born probability error satisfies
`∑ σ, |‖T' σ‖² - ‖T σ‖²| ≤ ε * (2 + ε)`. -/
theorem bornProb_l1_sub_le_of_eps {ι : Type*} [Fintype ι] {T T' : EuclideanSpace ℂ ι} {ε : ℝ}
    (hT : ‖T‖ = 1) (hε : ‖T' - T‖ ≤ ε) :
    ∑ σ : ι, |‖T'.ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2| ≤ ε * (2 + ε) := by
  have hε0 : 0 ≤ ε := le_trans (norm_nonneg _) hε
  have hT'_le : ‖T'‖ ≤ 1 + ε := by
    have htri : ‖T'‖ ≤ ‖T' - T‖ + ‖T‖ := by
      simpa [sub_add_cancel] using norm_add_le (T' - T) T
    linarith
  calc
    ∑ σ : ι, |‖T'.ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2|
        ≤ ‖T' - T‖ * (‖T'‖ + ‖T‖) := bornProb_l1_sub_le T T'
    _ ≤ ε * (2 + ε) := by
          have hsum : ‖T'‖ + ‖T‖ ≤ 2 + ε := by linarith
          exact mul_le_mul hε hsum (by positivity) hε0

/-- Exact expansion of the Born probability under a perturbation `T' = T + ε • A`
(`main.tex`, line 644). -/
theorem bornProb_pointwise_sub_eq {ι : Type*} (T A : EuclideanSpace ℂ ι) (ε : ℝ) (σ : ι) :
    ‖(T + (ε : ℂ) • A).ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2 =
      2 * ε * (star (T.ofLp σ) * A.ofLp σ).re + ε ^ 2 * ‖A.ofLp σ‖ ^ 2 := by
  have hsq (z : ℂ) : ‖z‖ ^ 2 = Complex.normSq z := (Complex.normSq_eq_norm_sq z).symm
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    hsq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_ofReal, Complex.star_def]
  have hre : (T.ofLp σ * (starRingEnd ℂ) ((ε : ℂ) * A.ofLp σ)).re =
      ε * ((starRingEnd ℂ) (T.ofLp σ) * A.ofLp σ).re := by
    simp only [map_mul, Complex.conj_ofReal]
    have hc : (T.ofLp σ * ((ε : ℂ) * (starRingEnd ℂ) (A.ofLp σ))).re =
        ((starRingEnd ℂ) (T.ofLp σ * ((ε : ℂ) * (starRingEnd ℂ) (A.ofLp σ)))).re :=
      (Complex.conj_re _).symm
    rw [hc]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre]
  ring

/-- Pointwise linear error propagation for `T_χ = T + ε • A`:
`|‖(T + ε • A) σ‖² - ‖T σ‖²| ≤ |ε| * (2 * ‖T‖ * ‖A‖ + |ε| * ‖A‖²)`. -/
theorem bornProb_pointwise_sub_le {ι : Type*} [Fintype ι] (T A : EuclideanSpace ℂ ι)
    (ε : ℝ) (σ : ι) :
    |‖(T + (ε : ℂ) • A).ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2| ≤
      |ε| * (2 * ‖T‖ * ‖A‖ + |ε| * ‖A‖ ^ 2) := by
  rw [bornProb_pointwise_sub_eq]
  have hTσ : ‖T.ofLp σ‖ ≤ ‖T‖ := PiLp.norm_apply_le T σ
  have hAσ : ‖A.ofLp σ‖ ≤ ‖A‖ := PiLp.norm_apply_le A σ
  have hre : |(star (T.ofLp σ) * A.ofLp σ).re| ≤ ‖T‖ * ‖A‖ := by
    calc
      |(star (T.ofLp σ) * A.ofLp σ).re| ≤ ‖star (T.ofLp σ) * A.ofLp σ‖ := Complex.abs_re_le_norm _
      _ = ‖T.ofLp σ‖ * ‖A.ofLp σ‖ := by rw [norm_mul, norm_star]
      _ ≤ ‖T‖ * ‖A‖ := mul_le_mul hTσ hAσ (norm_nonneg _) (norm_nonneg _)
  have hsq : ‖A.ofLp σ‖ ^ 2 ≤ ‖A‖ ^ 2 := by nlinarith [norm_nonneg (A.ofLp σ)]
  calc
    |2 * ε * (star (T.ofLp σ) * A.ofLp σ).re + ε ^ 2 * ‖A.ofLp σ‖ ^ 2|
        ≤ |2 * ε * (star (T.ofLp σ) * A.ofLp σ).re| + |ε ^ 2 * ‖A.ofLp σ‖ ^ 2| := abs_add_le _ _
    _ = 2 * |ε| * |(star (T.ofLp σ) * A.ofLp σ).re| + |ε| ^ 2 * ‖A.ofLp σ‖ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
            abs_mul, sq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖A.ofLp σ‖ ^ 2)]
          rw [abs_sq]
    _ ≤ 2 * |ε| * (‖T‖ * ‖A‖) + |ε| ^ 2 * ‖A‖ ^ 2 := by
          gcongr
    _ = |ε| * (2 * ‖T‖ * ‖A‖ + |ε| * ‖A‖ ^ 2) := by ring

/-- Normalizing a nonzero perturbed vector `T'` near a unit vector `T` increases the Frobenius
distance by at most a factor of `2`. -/
theorem norm_normalize_sub_le {ι : Type*} [Fintype ι] {T T' : EuclideanSpace ℂ ι}
    (hT : ‖T‖ = 1) (hT' : T' ≠ 0) :
    ‖((‖T'‖⁻¹ : ℝ) : ℂ) • T' - T‖ ≤ 2 * ‖T' - T‖ := by
  have hpos : 0 < ‖T'‖ := norm_pos_iff.mpr hT'
  have hdiff : ((‖T'‖⁻¹ : ℝ) : ℂ) • T' - T' = ((‖T'‖⁻¹ - 1 : ℝ) : ℂ) • T' := by
    push_cast
    rw [sub_smul, one_smul]
  have hnorm1 : ‖((‖T'‖⁻¹ : ℝ) : ℂ) • T' - T'‖ = |1 - ‖T'‖| := by
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : |‖T'‖⁻¹ - 1| * ‖T'‖ = |(‖T'‖⁻¹ - 1) * ‖T'‖| := by
      rw [abs_mul, abs_of_pos hpos]
    rw [hmul, sub_mul, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
  have hnorm2 : |1 - ‖T'‖| ≤ ‖T' - T‖ := by
    rw [← hT, abs_sub_comm]
    exact abs_norm_sub_norm_le T' T
  calc
    ‖((‖T'‖⁻¹ : ℝ) : ℂ) • T' - T‖
        = ‖(((‖T'‖⁻¹ : ℝ) : ℂ) • T' - T') + (T' - T)‖ := by abel_nf
    _ ≤ ‖((‖T'‖⁻¹ : ℝ) : ℂ) • T' - T'‖ + ‖T' - T‖ := norm_add_le _ _
    _ = |1 - ‖T'‖| + ‖T' - T‖ := by rw [hnorm1]
    _ ≤ 2 * ‖T' - T‖ := by linarith

open scoped Cslib.Probability.PMF in
/-- The statistical (total variation) distance between the Born measurement distributions of two
unit state vectors `T, T'` is bounded by their Euclidean / Frobenius distance `‖T' - T‖`. -/
theorem measure_dist_le_norm_sub {ι : Type*} [Fintype ι] {T T' : EuclideanSpace ℂ ι}
    (hT : ‖T‖ = 1) (hT' : ‖T'‖ = 1) :
    dist (Cslib.Quantum.measure T hT) (Cslib.Quantum.measure T' hT') ≤ ‖T' - T‖ := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hsum :
      ∑ σ : ι, |(Cslib.Quantum.measure T hT σ).toReal -
          (Cslib.Quantum.measure T' hT' σ).toReal| =
        ∑ σ : ι, |‖T'.ofLp σ‖ ^ 2 - ‖T.ofLp σ‖ ^ 2| := by
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _), abs_sub_comm]
  rw [hsum]
  have h := bornProb_l1_sub_le_of_unit hT hT'
  linarith

/-! ### Deterministic Top-K Selection over Finite Types -/

private noncomputable def topKLe {α : Type*} (f : α → ℝ) (a b : α) : Bool := by
  classical exact decide (f b ≤ f a)

private lemma topKLe_eq_true_iff {α : Type*} (f : α → ℝ) (a b : α) :
    topKLe f a b = true ↔ f b ≤ f a := by
  unfold topKLe
  classical
  simp

/-- The sorted list of all elements of a finite type `α` in descending order of `f : α → ℝ`,
truncated to at most `K` elements. -/
noncomputable def topKList {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ) : List α :=
  ((Finset.univ : Finset α).toList.mergeSort (topKLe f)).take K

private lemma topK_rel_trans {α : Type*} (f : α → ℝ) :
    ∀ (a b c : α), topKLe f a b = true → topKLe f b c = true → topKLe f a c = true := by
  intro a b c hab hbc
  rw [topKLe_eq_true_iff] at hab hbc ⊢
  exact le_trans hbc hab

private lemma topK_rel_total {α : Type*} (f : α → ℝ) :
    ∀ (a b : α), (topKLe f a b || topKLe f b a) = true := by
  intro a b
  rw [Bool.or_eq_true, topKLe_eq_true_iff, topKLe_eq_true_iff]
  exact le_total (f b) (f a)

/-- The length of `topKList K f` is `min K (Fintype.card α)`. -/
theorem topKList_length {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ) :
    (topKList K f).length = min K (Fintype.card α) := by
  unfold topKList
  rw [List.length_take, List.length_mergeSort, Finset.length_toList, Finset.card_univ]

/-- The elements returned by `topKList K f` are pairwise distinct. -/
theorem topKList_nodup {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ) :
    (topKList K f).Nodup := by
  unfold topKList
  exact ((List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)).take

/-- The elements of `topKList K f` are ordered in non-increasing order of `f`. -/
theorem topKList_pairwise {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ) :
    (topKList K f).Pairwise (fun a b ↦ f b ≤ f a) := by
  unfold topKList
  have hp := List.pairwise_mergeSort (le := topKLe f)
    (topK_rel_trans f) (topK_rel_total f) (Finset.univ : Finset α).toList
  exact hp.take.imp fun h ↦ (topKLe_eq_true_iff f _ _).mp h

/-- Every element selected in `topKList K f` has score at least that of any unselected element. -/
theorem topKList_ge_of_not_mem {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ)
    {a b : α} (ha : a ∈ topKList K f) (hb : b ∉ topKList K f) : f b ≤ f a := by
  unfold topKList at ha hb
  set L := (Finset.univ : Finset α).toList.mergeSort (topKLe f)
  have hperm := List.mergeSort_perm (Finset.univ : Finset α).toList (topKLe f)
  have hbL : b ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ b))
  have hsplit : L = L.take K ++ L.drop K := (List.take_append_drop K L).symm
  have hb_drop : b ∈ L.drop K := by
    rw [hsplit, List.mem_append] at hbL
    exact hbL.resolve_left hb
  have hp := List.pairwise_mergeSort (le := topKLe f)
    (topK_rel_trans f) (topK_rel_total f) (Finset.univ : Finset α).toList
  have hp_app : (L.take K ++ L.drop K).Pairwise (fun x y ↦ topKLe f x y = true) := by
    rwa [← hsplit]
  have hrel := (List.pairwise_append.mp hp_app).2.2 a ha b hb_drop
  exact (topKLe_eq_true_iff f a b).mp hrel

/-- If at most `K` elements of `α` have strictly positive score, then every
positive-score element belongs to `topKList K f`. -/
theorem mem_topKList_of_pos {α : Type*} [Fintype α] {K : ℕ} {f : α → ℝ}
    (hsupp : (Finset.univ.filter fun x ↦ 0 < f x).card ≤ K)
    {x : α} (hx : 0 < f x) : x ∈ topKList K f := by
  classical
  by_contra hnx
  have hsub : (topKList K f).toFinset ⊆ Finset.univ.filter (fun y ↦ 0 < f y) := by
    intro y hy
    rw [List.mem_toFinset] at hy
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ y, lt_of_lt_of_le hx (topKList_ge_of_not_mem K f hy hnx)⟩
  have hstrict : (topKList K f).toFinset ⊂ Finset.univ.filter (fun y ↦ 0 < f y) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have hx_mem : x ∈ (topKList K f).toFinset := by
      rw [heq, Finset.mem_filter]
      exact ⟨Finset.mem_univ x, hx⟩
    exact hnx (List.mem_toFinset.mp hx_mem)
  have hcard_lt : (topKList K f).toFinset.card < (Finset.univ.filter fun y ↦ 0 < f y).card :=
    Finset.card_lt_card hstrict
  have hcard_eq : (topKList K f).toFinset.card = min K (Fintype.card α) := by
    rw [List.toFinset_card_of_nodup (topKList_nodup K f), topKList_length]
  have hcard_pos_le : (Finset.univ.filter fun y ↦ 0 < f y).card ≤ Fintype.card α := by
    simpa using Finset.card_le_univ (Finset.univ.filter fun y ↦ 0 < f y)
  have hle_min : (Finset.univ.filter fun y ↦ 0 < f y).card ≤ min K (Fintype.card α) :=
    le_min hsupp hcard_pos_le
  omega

/-- Indexed top-$K$ selection `Fin (min K (Fintype.card α)) → α`. -/
noncomputable def topKFun {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ) :
    Fin (min K (Fintype.card α)) → α :=
  fun m ↦ (topKList K f).get (m.cast (topKList_length K f).symm)

/-- The indexed top-$K$ selection is injective. -/
theorem topKFun_injective {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ) :
    Function.Injective (topKFun K f) := by
  intro i j hij
  have hnodup := (List.nodup_iff_injective_get.mp (topKList_nodup K f)) hij
  exact Fin.ext (by simpa using congr_arg Fin.val hnodup)

/-- Every element in the range of `topKFun K f` lies in `topKList K f`. -/
theorem topKFun_mem {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ)
    (m : Fin (min K (Fintype.card α))) : topKFun K f m ∈ topKList K f :=
  List.get_mem _ _

/-- Membership in `topKList K f` is equivalent to lying in the range of `topKFun K f`. -/
theorem mem_topKList_iff_exists_topKFun {α : Type*} [Fintype α] (K : ℕ) (f : α → ℝ) (a : α) :
    a ∈ topKList K f ↔ ∃ m, topKFun K f m = a := by
  constructor
  · intro ha
    rw [List.mem_iff_get] at ha
    obtain ⟨m, hm⟩ := ha
    exact ⟨m.cast (topKList_length K f), hm⟩
  · rintro ⟨m, rfl⟩
    exact topKFun_mem K f m

end Papers.arxiv_2602_02245

end
