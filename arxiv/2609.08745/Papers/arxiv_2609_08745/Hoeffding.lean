module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayanava Dasgupta, Naqueeb Ahmad Warsi,
   Premanshu Chatterjee, "Uniqueness, Cramér-Rao Efficiency and Concentration Bounds for Quantum
   U-Statistics", arXiv:2609.08745 (v1), https://arxiv.org/abs/2609.08745. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08745.PolyKernel
public import Papers.arxiv_2609_08745.Uniqueness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantum Hoeffding Decomposition and Asymptotic Leading Variance

Formalizes Section II-E (`\eqref{eq:implication1}`–`\eqref{eq:implication2}`) and Section IV
(`\eqref{eq:hoeffding_decomp_var}`, `\eqref{eq:grad_marg_connection}`) of `arXiv:2609.08745v1`
under standard Lean axioms:
1. Marginal restriction `marginalOfCard`, single-site contraction, centered `hoeffdingTerm`, and
   `r`-copy Hoeffding projections `hoeffdingProj`.
2. Subset Möbius inversion (`liftSubset_eq_sum_hoeffdingTerm`) and U-statistic Hoeffding expansions
   (`uStat_eq_sum_hoeffdingProj`, `uStat_sub_qExpect_eq_sum_hoeffdingProj`).
3. Orthogonality (`trace_kroneckerPower_mul_hoeffdingTerm_mul_eq_zero`) and quantum Hoeffding
   variance decomposition (`qVar_uStat_eq_sum_hoeffdingProj`, citing Lemma 6.4 of Guță–Butucea).
4. Explicit `O(1/n^2)` bounds and leading variance limits (`qVar_uStat_sub_firstMarginal_le`,
   `qVar_permInvariant_eq_grad_add_O_inv_sq`, `tendsto_mul_qVar_permInvariant_eq_qVar_polyGrad`).

## Source correspondence

Source: `main.tex` (`arXiv:2609.08745v1`). Second-order Hessians,
degenerate variance scaling, and asymptotic Cramér-Rao efficiency are in `DegenerateVariance.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2609_08745

section MarginalRestriction

/-! ### Marginal Restriction `marginalOfCard` and Single-Site Contraction -/

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] [DecidableEq d] in
private lemma matrix_eqRec_eq_submatrix {a b : ℕ} (h : a = b)
    (K : Matrix (Fin a → d) (Fin a → d) ℂ) : (h ▸ K : Matrix (Fin b → d) (Fin b → d) ℂ) =
      K.submatrix (fun x i ↦ x (finCongr h i)) (fun y i ↦ y (finCongr h i)) := by subst h; rfl

private lemma matrix_eqRec_isPermInvariant {a b : ℕ} (h : a = b)
    {K : Matrix (Fin a → d) (Fin a → d) ℂ} (hK : IsPermInvariant K) :
    IsPermInvariant (h ▸ K : Matrix (Fin b → d) (Fin b → d) ℂ) := by subst h; exact hK

omit [Fintype d] [DecidableEq d] in
private lemma matrix_eqRec_isHermitian {a b : ℕ} (h : a = b)
    {K : Matrix (Fin a → d) (Fin a → d) ℂ} (hK : K.IsHermitian) :
    (h ▸ K : Matrix (Fin b → d) (Fin b → d) ℂ).IsHermitian := by subst h; exact hK

omit [DecidableEq d] in
theorem trace_eqRec_mul {a b : ℕ} (h : a = b) (A : Matrix (Fin a → d) (Fin a → d) ℂ)
    (B : Matrix (Fin b → d) (Fin b → d) ℂ) : ((h ▸ A) * B).trace =
      (A * B.submatrix (fun (x : Fin a → d) (i : Fin b) ↦ x (finCongr h.symm i))
        (fun (y : Fin a → d) (i : Fin b) ↦ y (finCongr h.symm i))).trace := by subst h; rfl

/-- Restrict a `k`-copy kernel `K` to its `r`-th order marginal kernel (`r ≤ k`) by tracing out
the last `k - r` subsystems against `ρ`. -/
def marginalOfCard {k : ℕ} (r : ℕ) (hr : r ≤ k) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) : Matrix (Fin r → d) (Fin r → d) ℂ :=
  marginalKernel r (k - r) ((Nat.add_sub_of_le hr).symm ▸ K) ρ

theorem marginalOfCard_def {k : ℕ} (r : ℕ) (hr : r ≤ k) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) :
    marginalOfCard r hr K ρ = marginalKernel r (k - r) ((Nat.add_sub_of_le hr).symm ▸ K) ρ := rfl

theorem marginalOfCard_apply {k : ℕ} (r : ℕ) (hr : r ≤ k) (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) (u₁ u₂ : Fin r → d) :
    marginalOfCard r hr K ρ u₁ u₂ = ∑ v : Fin (k - r) → d, ∑ w : Fin (k - r) → d,
      K (Fin.append u₁ v ∘ finCongr (Nat.add_sub_of_le hr).symm)
        (Fin.append u₂ w ∘ finCongr (Nat.add_sub_of_le hr).symm) *
        ρ.kroneckerPower (Fin (k - r)) w v := by
  rw [marginalOfCard_def, marginalKernel_apply, matrix_eqRec_eq_submatrix]
  simp only [Matrix.submatrix_apply]; rfl

theorem isPermInvariant_marginalOfCard {k : ℕ} (r : ℕ) (hr : r ≤ k)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : IsPermInvariant K) (ρ : Matrix d d ℂ) :
    IsPermInvariant (marginalOfCard r hr K ρ) :=
  IsPermInvariant.marginalKernel (matrix_eqRec_isPermInvariant (Nat.add_sub_of_le hr).symm hK) ρ

theorem isHermitian_marginalOfCard {k : ℕ} (r : ℕ) (hr : r ≤ k)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) : (marginalOfCard r hr K ρ).IsHermitian :=
  IsHermitian.marginalKernel r (k - r) (matrix_eqRec_isHermitian (Nat.add_sub_of_le hr).symm hK) hρ

theorem trace_marginalOfCard_mul {k : ℕ} (r : ℕ) (hr : r ≤ k)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ)
    (X : Matrix (Fin r → d) (Fin r → d) ℂ) : (marginalOfCard r hr K ρ * X).trace =
      (((Nat.add_sub_of_le hr).symm ▸ K) * padBlock X (ρ.kroneckerPower (Fin (k - r)))).trace :=
  trace_marginalKernel_mul r (k - r) _ ρ X

theorem marginalOfCard_zero_trace {k : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) : marginalOfCard 0 (Nat.zero_le k) K ρ =
      (K * ρ.kroneckerPower (Fin k)).trace • (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) := by
  have htr : (marginalOfCard 0 (Nat.zero_le k) K ρ).trace =
      (K * ρ.kroneckerPower (Fin k)).trace := by
    have h := trace_marginalOfCard_mul 0 (Nat.zero_le k) K ρ 1
    rw [Matrix.mul_one, trace_eqRec_mul] at h; rw [h]; congr 2; ext x y
    simp only [Matrix.submatrix_apply, padBlock_apply, Matrix.one_apply,
      Matrix.kroneckerPower_apply]
    rw [ite_eq_left_iff.mpr fun hc ↦ absurd (Subsingleton.elim _ _) hc, one_mul]
    refine Fintype.prod_equiv (finCongr (Nat.sub_zero k)) _ (fun j : Fin k ↦ ρ (x j) (y j))
      fun j ↦ by simp only [Function.comp_apply]; rw [show finCongr (Nat.add_sub_of_le
        (Nat.zero_le k)) (Fin.natAdd 0 j) = finCongr (Nat.sub_zero k) j from
          Fin.ext (by simp [finCongr_apply])]
  ext u₁ u₂; rw [Subsingleton.elim u₁ default, Subsingleton.elim u₂ default]
  rw [Matrix.trace, Fintype.sum_unique] at htr
  simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using htr

theorem marginalOfCard_zero {k : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    marginalOfCard 0 (Nat.zero_le k) K ρ =
      (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) := by
  rw [marginalOfCard_zero_trace, trace_mul_eq_ofReal_qExpect
    (by rw [kroneckerPower_eq_piKronecker]; exact Matrix.IsHermitian.piKronecker fun _ ↦ hρ) hK]

theorem marginalOfCard_self (k : ℕ) (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    marginalOfCard k (le_refl k) K ρ = K := by
  refine eq_of_forall_isHermitian_trace_mul_eq fun X _ ↦ ?_
  rw [trace_marginalOfCard_mul k (le_refl k) K ρ X, trace_eqRec_mul]; congr 2; ext x y
  have : IsEmpty (Fin (k - k)) := ⟨fun i ↦ by have := i.isLt; omega⟩
  simp only [Matrix.submatrix_apply, padBlock_apply, Matrix.kroneckerPower_apply,
    Fintype.prod_empty, mul_one]
  exact congrArg₂ X (funext fun i ↦ congrArg x (Fin.ext (by simp)))
    (funext fun i ↦ congrArg y (Fin.ext (by simp)))

theorem marginalOfCard_one {k m : ℕ} (hkm : k = m + 1)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) : marginalOfCard 1 (by omega) K ρ =
      (firstMarginalKernel (hkm ▸ K) ρ).submatrix (fun u : Fin 1 → d ↦ u 0)
        (fun u : Fin 1 → d ↦ u 0) := by
  subst hkm; refine eq_of_forall_isHermitian_trace_mul_eq fun X₁ _ ↦ ?_
  let e : (Fin 1 → d) ≃ d := Equiv.funUnique (Fin 1) d
  let X₀ : Matrix d d ℂ := X₁.submatrix e.symm e.symm
  have hX₁ : X₁ = X₀.submatrix e e := by
    ext u v; simp only [X₀, Matrix.submatrix_apply, e, Equiv.funUnique_symm_apply,
      Equiv.funUnique_apply]
    exact congrArg₂ X₁ (funext fun i ↦ congrArg u (Subsingleton.elim i 0))
      (funext fun i ↦ congrArg v (Subsingleton.elim i 0))
  have hsub_tr : ((firstMarginalKernel K ρ).submatrix e e * X₁).trace =
      (firstMarginalKernel K ρ * X₀).trace := by
    rw [hX₁, Matrix.submatrix_mul_equiv _ _ e e e]; simp only [Matrix.trace, Matrix.diag_apply,
      Matrix.submatrix_apply]; exact Equiv.sum_comp e fun a ↦ (firstMarginalKernel K ρ * X₀) a a
  rw [show (fun u : Fin 1 → d ↦ u 0) = e from rfl, hsub_tr, trace_firstMarginalKernel_mul,
    trace_marginalOfCard_mul, trace_eqRec_mul]; congr 2; ext x y
  simp only [Matrix.submatrix_apply, padBlock_apply, Matrix.kroneckerPower_apply, X₀, e,
    Equiv.funUnique_symm_apply, Matrix.piKronecker_apply, Fin.prod_univ_succ, Fin.cases_zero]
  have h0 (z : Fin (m + 1) → d) : ((fun i ↦ z (finCongr (Nat.add_sub_of_le
      (by omega : 1 ≤ m + 1)) i)) ∘ Fin.castAdd (m + 1 - 1)) = fun _ ↦ z 0 :=
    funext fun i ↦ congrArg z (Fin.ext (by simp [Subsingleton.elim i 0]))
  rw [h0 x, h0 y]; congr 1; simp_rw [Fin.cases_succ]
  exact Fintype.prod_equiv (finCongr (by omega : m + 1 - 1 = m)) _
    (fun j : Fin m ↦ ρ (x j.succ) (y j.succ)) fun j ↦ by
      simp only [Function.comp_apply, show finCongr (Nat.add_sub_of_le (by omega : 1 ≤ m + 1))
        (Fin.natAdd 1 j) = (finCongr (by omega : m + 1 - 1 = m) j).succ from Fin.ext (by simp)]

theorem marginalKernel_one_marginalOfCard {k r : ℕ} (hr1 : r + 1 ≤ k)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    marginalKernel r 1 (marginalOfCard (r + 1) hr1 K ρ) ρ =
      marginalOfCard r (Nat.le_of_succ_le hr1) K ρ := by
  refine eq_of_forall_isHermitian_trace_mul_eq fun X _ ↦ ?_
  rw [trace_marginalKernel_mul, trace_marginalOfCard_mul,
    trace_marginalOfCard_mul r (Nat.le_of_succ_le hr1) K ρ X, trace_eqRec_mul, trace_eqRec_mul]
  congr 2; ext x y
  simp only [Matrix.submatrix_apply, padBlock_apply, Matrix.kroneckerPower_apply, Fin.prod_univ_one]
  have hcast (z : Fin k → d) : ((fun i ↦ z (finCongr (Nat.add_sub_of_le hr1) i)) ∘
      Fin.castAdd (k - (r + 1))) ∘ Fin.castAdd 1 = (fun i ↦ z (finCongr
        (Nat.add_sub_of_le (Nat.le_of_succ_le hr1)) i)) ∘ Fin.castAdd (k - r) :=
    funext fun i ↦ congrArg z (Fin.ext (by simp))
  rw [hcast x, hcast y, mul_assoc]; congr 1
  let f : Fin ((k - (r + 1)) + 1) → ℂ := fun t ↦ ρ (x (finCongr (Nat.add_sub_of_le hr1)
    ⟨r + t.1, by omega⟩)) (y (finCongr (Nat.add_sub_of_le hr1) ⟨r + t.1, by omega⟩))
  have h0 := Fintype.prod_equiv (finCongr (by omega : k - r = (k - (r + 1)) + 1))
    (fun j : Fin (k - r) ↦ ρ (((fun i ↦ x (finCongr (Nat.add_sub_of_le
      (Nat.le_of_succ_le hr1)) i)) ∘ Fin.natAdd r) j) (((fun i ↦ y (finCongr
        (Nat.add_sub_of_le (Nat.le_of_succ_le hr1)) i)) ∘ Fin.natAdd r) j)) f
    fun j ↦ by dsimp [f]; congr 2
  rw [h0, Fin.prod_univ_succ]
  refine (congrArg₂ (· * ·) (by dsimp [f]; congr 2) (Finset.prod_congr rfl fun j _ ↦ ?_)).symm
  dsimp only [f, Function.comp_apply]
  rw [show finCongr (Nat.add_sub_of_le hr1) ⟨r + j.succ.1, by omega⟩ =
    finCongr (Nat.add_sub_of_le hr1) (Fin.natAdd (r + 1) j) from
      Fin.ext (by simp [finCongr_apply]; omega)]

omit [Fintype d] in
theorem liftSubset_trans {a b c : ℕ} (e₁ : Fin a ↪ Fin b) (e₂ : Fin b ↪ Fin c)
    (M : Matrix (Fin a → d) (Fin a → d) ℂ) :
    liftSubset e₂ (liftSubset e₁ M) = liftSubset (e₁.trans e₂) M := by
  ext x y; simp only [liftSubset_apply, Function.comp_apply]
  have hiff : ((∀ j : Fin c, j ∉ Set.range e₂ → x j = y j) ∧ (∀ i : Fin b, i ∉ Set.range e₁ →
      x (e₂ i) = y (e₂ i))) ↔ ∀ k : Fin c, k ∉ Set.range (e₁.trans e₂) → x k = y k :=
    ⟨fun ⟨h2, h1⟩ k hk ↦ if hk2 : k ∈ Set.range e₂ then
        let ⟨i, hi⟩ := hk2; by subst hi; exact h1 i fun ⟨t, ht⟩ ↦ hk ⟨t, congrArg e₂ ht⟩
      else h2 k hk2, fun h12 ↦ ⟨fun j hj ↦ h12 j fun ⟨t, ht⟩ ↦ hj ⟨e₁ t, ht⟩,
        fun i hi ↦ h12 (e₂ i) fun ⟨t, ht⟩ ↦ hi ⟨t, e₂.injective ht⟩⟩⟩
  split_ifs with h2 h1 h12 h12' h12'' <;>
    first | rfl | exact absurd (hiff.mp ⟨h2, h1⟩) h12 |
      exact absurd (hiff.mpr h12').2 h1 | exact absurd (hiff.mpr h12'').1 h2

/-- Append one fresh coordinate `x ∉ Set.range e` at `Fin.last r` of `Fin (r + 1)`. -/
def snocEmb {r n : ℕ} (e : Fin r ↪ Fin n) (x : Fin n) (hx : x ∉ Set.range e) :
    Fin (r + 1) ↪ Fin n where
  toFun := Fin.lastCases x e
  inj' a b h := by
    induction a using Fin.lastCases <;> induction b using Fin.lastCases
    · rfl
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd ⟨_, h.symm⟩ hx
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd ⟨_, h⟩ hx
    · simp only [Fin.lastCases_castSucc] at h; exact congrArg Fin.castSucc (e.injective h)

@[simp] theorem snocEmb_apply {r n : ℕ} (e : Fin r ↪ Fin n) (x : Fin n) (hx : x ∉ Set.range e)
    (i : Fin (r + 1)) : snocEmb e x hx i = Fin.lastCases x e i := rfl

omit [Fintype d] [DecidableEq d] in
private lemma range_snocEmb {r n : ℕ} (e : Fin r ↪ Fin n) (x : Fin n) (hx : x ∉ Set.range e) :
    Set.range (snocEmb e x hx) = insert x (Set.range e) := by
  ext j; refine ⟨fun ⟨i, hi⟩ ↦ ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => exact Or.inl (by simpa using hi.symm)
    | cast a => exact Or.inr ⟨a, by simpa using hi⟩
  · rintro (rfl | ⟨a, rfl⟩)
    · exact ⟨Fin.last r, by simp⟩
    · exact ⟨a.castSucc, by simp⟩

omit [Fintype d] [DecidableEq d] in
private lemma comp_snocEmb_eq_append {r n : ℕ} (e : Fin r ↪ Fin n) (x : Fin n)
    (hx : x ∉ Set.range e) (w : Fin n → d) :
    w ∘ snocEmb e x hx = Fin.append (w ∘ e) (fun _ : Fin 1 ↦ w x) := by
  ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [Function.comp_apply, Fin.append_left, snocEmb_apply]
    exact congrArg w (Fin.lastCases_castSucc a)
  · rw [Function.comp_apply, Fin.append_right, snocEmb_apply,
      show Fin.natAdd r b = Fin.last r from Fin.ext (by simp), Fin.lastCases_last]

/-- **Single-site partial-trace compatibility**: tracing out coordinate `x` against `ρ` reduces a
kernel lifted onto `snocEmb eB x hx` to its `r`-th order marginal `marginalKernel r 1 A ρ` lifted
onto `eB`, in the presence of any operator `M` supported away from `x`. -/
theorem trace_liftSubset_snoc_mul_kroneckerPower {r n : ℕ} (eB : Fin r ↪ Fin n) {x : Fin n}
    (hx : x ∉ Set.range eB) (A : Matrix (Fin (r + 1) → d) (Fin (r + 1) → d) ℂ)
    {T : Finset (Fin n)} (hxT : x ∉ T) {M : Matrix (Fin n → d) (Fin n → d) ℂ}
    (hM : IsSupportedOn T M) {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    (liftSubset (snocEmb eB x hx) A * M * ρ.kroneckerPower (Fin n)).trace =
      (liftSubset eB (marginalKernel r 1 A ρ) * M * ρ.kroneckerPower (Fin n)).trace := by
  classical
  obtain ⟨BM, hBM⟩ := hM; let sp := Matrix.piSplitRight x (fun _ : Fin n ↦ d)
  let eB' : Fin r ↪ {j : Fin n // j ≠ x} :=
    ⟨fun i ↦ ⟨eB i, fun h ↦ hx ⟨i, h⟩⟩, fun _ _ h ↦ eB.injective (congrArg Subtype.val h)⟩
  let M0 : Matrix ({j : Fin n // j ≠ x} → d) ({j : Fin n // j ≠ x} → d) ℂ := Matrix.of fun τ₁ τ₂ ↦
    if ∀ j : {j : Fin n // j ≠ x}, j.1 ∉ T → τ₁ j = τ₂ j then
      BM (fun t ↦ τ₁ ⟨t.1, fun h ↦ hxT (h ▸ t.2)⟩) (fun t ↦ τ₂ ⟨t.1, fun h ↦ hxT (h ▸ t.2)⟩)
    else 0
  have hcond (p : Fin n → Prop) (hpx : ¬p x) (τ₁ τ₂ : {j : Fin n // j ≠ x} → d) (a₁ a₂ : d) :
      (∀ j : Fin n, ¬p j → sp.symm (τ₁, a₁) j = sp.symm (τ₂, a₂) j) ↔
        a₁ = a₂ ∧ ∀ j : {j : Fin n // j ≠ x}, ¬p j.1 → τ₁ j = τ₂ j :=
    ⟨fun h ↦ ⟨by simpa [sp] using h x hpx, fun j hj ↦ by simpa [sp, j.2] using h j.1 hj⟩,
      fun ⟨ha, hτ⟩ j hj ↦ if hjx : j = x then by subst hjx; simpa [sp] using ha
        else by simpa [sp, hjx] using hτ ⟨j, hjx⟩ hj⟩
  have hcond_snoc (τ₁ τ₂ : {j : Fin n // j ≠ x} → d) (a₁ a₂ : d) : (∀ j : Fin n,
      j ∉ Set.range (snocEmb eB x hx) → sp.symm (τ₁, a₁) j = sp.symm (τ₂, a₂) j) ↔
        ∀ j : {j : Fin n // j ≠ x}, j.1 ∉ Set.range eB → τ₁ j = τ₂ j := by
    rw [range_snocEmb]
    refine ⟨fun h j hj ↦ by simpa [sp, j.2] using h j.1 (by simp [Set.mem_insert_iff, j.2, hj]),
      fun h j hj ↦ ?_⟩
    have hjx : j ≠ x := fun h' ↦ hj (Set.mem_insert_iff.mpr (Or.inl h'))
    simpa [sp, hjx] using h ⟨j, hjx⟩ fun h' ↦ hj (Set.mem_insert_of_mem x h')
  have hMsp : Matrix.sitePerm x M = M0 ⊗ₖ (1 : Matrix d d ℂ) := by
    ext ⟨τ₁, a₁⟩ ⟨τ₂, a₂⟩
    simp only [Matrix.sitePerm_apply, hBM, Matrix.kronecker_apply, Matrix.one_apply, M0,
      Matrix.of_apply]
    change (if ∀ j : Fin n, j ∉ T → sp.symm (τ₁, a₁) j = sp.symm (τ₂, a₂) j then
        BM (sp.symm (τ₁, a₁) ∘ Subtype.val) (sp.symm (τ₂, a₂) ∘ Subtype.val) else 0) =
      (if ∀ j : {j : Fin n // j ≠ x}, j.1 ∉ T → τ₁ j = τ₂ j then
        BM (fun t ↦ τ₁ ⟨t.1, fun h ↦ hxT (h ▸ t.2)⟩) (fun t ↦ τ₂ ⟨t.1, fun h ↦ hxT (h ▸ t.2)⟩)
      else 0) * if a₁ = a₂ then 1 else 0
    by_cases ha : a₁ = a₂ <;> by_cases hτ : ∀ j : {j : Fin n // j ≠ x}, j.1 ∉ T → τ₁ j = τ₂ j
    · subst ha; have hL := (hcond (· ∈ T) hxT τ₁ τ₂ a₁ a₁).mpr ⟨rfl, hτ⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hL h, ite_eq_left_iff.mpr fun h ↦ absurd hτ h,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
      refine congrArg₂ BM (funext fun t ↦ ?_) (funext fun t ↦ ?_) <;>
        simp [sp, show t.1 ≠ x from fun h ↦ hxT (h ▸ t.2)]
    all_goals
      have hL : ¬∀ j : Fin n, j ∉ T → sp.symm (τ₁, a₁) j = sp.symm (τ₂, a₂) j := fun h ↦ by
        obtain ⟨h1, h2⟩ := (hcond (· ∈ T) hxT τ₁ τ₂ a₁ a₂).mp h; first | exact hτ h2 | exact ha h1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hL]
      first | rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ, zero_mul] |
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha, mul_zero]
  let Pρ : Matrix ({j : Fin n // j ≠ x} → d) ({j : Fin n // j ≠ x} → d) ℂ :=
    Matrix.piKronecker fun _ ↦ ρ
  have hexp (X : Matrix (Fin n → d) (Fin n → d) ℂ) : (X * M * ρ.kroneckerPower (Fin n)).trace =
      ∑ τ₁, ∑ τ₂, ∑ a₁, ∑ a₂, X (sp.symm (τ₁, a₁)) (sp.symm (τ₂, a₂)) * (M0 * Pρ) τ₂ τ₁ *
        ρ a₂ a₁ := by
    rw [← Matrix.trace_sitePerm x, Matrix.sitePerm_mul, Matrix.sitePerm_mul, hMsp,
      kroneckerPower_eq_piKronecker, Matrix.sitePerm_piKronecker,
      Matrix.mul_assoc (Matrix.sitePerm x X), ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.sitePerm_apply, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ₂ _ ↦ Finset.sum_congr rfl fun a₁ _ ↦
      Finset.sum_congr rfl fun a₂ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  have hsp_comp (τ : {j : Fin n // j ≠ x} → d) (a : d) : sp.symm (τ, a) ∘ eB = τ ∘ eB' :=
    funext fun i ↦ Matrix.piSplitRight_symm_apply_ne (α := fun _ : Fin n ↦ d) (eB' i).2 τ a
  have hmarg_eq (τ₁ τ₂ : {j : Fin n // j ≠ x} → d) : (∑ a₁ : d, ∑ a₂ : d,
      A (Fin.append (τ₁ ∘ eB') (fun _ ↦ a₁)) (Fin.append (τ₂ ∘ eB') (fun _ ↦ a₂)) * ρ a₂ a₁) =
      marginalKernel r 1 A ρ (τ₁ ∘ eB') (τ₂ ∘ eB') := by
    rw [marginalKernel_apply]; let e1 : (Fin 1 → d) ≃ d := Equiv.funUnique (Fin 1) d
    symm; refine Fintype.sum_equiv e1 _ _ fun v ↦ Fintype.sum_equiv e1 _ _ fun w ↦ ?_
    have hv : v = fun _ ↦ e1 v := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
    have hw : w = fun _ ↦ e1 w := funext fun i ↦ congrArg w (Subsingleton.elim i 0)
    rw [Matrix.kroneckerPower_apply, Fin.prod_univ_one]; conv_lhs => rw [hv, hw]; rfl
  have hx_val (τ : {j : Fin n // j ≠ x} → d) (a : d) :
      (fun _ : Fin 1 ↦ sp.symm (τ, a) x) = fun _ : Fin 1 ↦ a := by simp [sp]
  rw [hexp, hexp]; refine Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  simp only [liftSubset_apply, hcond_snoc, hcond (· ∈ Set.range eB) hx τ₁ τ₂,
    comp_snocEmb_eq_append, hsp_comp, hx_val]
  by_cases hτ : ∀ j : {j : Fin n // j ≠ x}, j.1 ∉ Set.range eB → τ₁ j = τ₂ j
  · simp only [eq_true hτ, and_true, ↓reduceIte]
    have hL : (∑ a₁ : d, ∑ a₂ : d, A (Fin.append (τ₁ ∘ eB') fun _ ↦ a₁)
        (Fin.append (τ₂ ∘ eB') fun _ ↦ a₂) * (M0 * Pρ) τ₂ τ₁ * ρ a₂ a₁) =
        marginalKernel r 1 A ρ (τ₁ ∘ eB') (τ₂ ∘ eB') * (M0 * Pρ) τ₂ τ₁ := by
      simp_rw [mul_right_comm _ ((M0 * Pρ) τ₂ τ₁) _, ← Finset.sum_mul, hmarg_eq]
    have hR : (∑ a₁ : d, ∑ a₂ : d, (if a₁ = a₂ then marginalKernel r 1 A ρ (τ₁ ∘ eB')
        (τ₂ ∘ eB') else 0) * (M0 * Pρ) τ₂ τ₁ * ρ a₂ a₁) =
        marginalKernel r 1 A ρ (τ₁ ∘ eB') (τ₂ ∘ eB') * (M0 * Pρ) τ₂ τ₁ := by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        ← Finset.mul_sum]; exact (congrArg (_ * ·) hρ).trans (mul_one _)
    rw [hL, hR]
  · simp only [eq_false hτ, and_false, ↓reduceIte, zero_mul, Finset.sum_const_zero]

private lemma liftSubset_orderEmb_eq {k r₁ r₂ n : ℕ} (S : Finset (Fin n)) (hr : r₁ = r₂)
    (h1 : S.card = r₁) (h2 : S.card = r₂) (h1k : r₁ ≤ k) (h2k : r₂ ≤ k)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    liftSubset (S.orderEmbOfFin h1).toEmbedding (marginalOfCard r₁ h1k K ρ) =
      liftSubset (S.orderEmbOfFin h2).toEmbedding (marginalOfCard r₂ h2k K ρ) := by subst hr; rfl

omit [Fintype d] in
private lemma liftSubset_univ_orderEmb {r : ℕ} (hcard : (Finset.univ : Finset (Fin r)).card = r)
    (M : Matrix (Fin r → d) (Fin r → d) ℂ) :
    liftSubset ((Finset.univ : Finset (Fin r)).orderEmbOfFin hcard).toEmbedding M = M := by
  let idEmb : Fin r ↪o Fin r := ⟨Function.Embedding.refl _, Iff.rfl⟩
  rw [show (Finset.univ : Finset (Fin r)).orderEmbOfFin hcard = idEmb from
    (Finset.orderEmbOfFin_unique' hcard fun _ ↦ Finset.mem_univ _).symm]
  ext x y; rw [liftSubset_apply,
    ite_eq_left_iff.mpr fun h ↦ absurd (fun j hj ↦ False.elim (hj ⟨j, rfl⟩)) h]; rfl

/-- Lift the `|A|`-th order marginal kernel of `K` onto the subsystem `A ⊆ Fin n`. -/
def liftMarg {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ)
    (A : Finset (Fin n)) (hA : A.card ≤ k) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  liftSubset (A.orderEmbOfFin rfl).toEmbedding (marginalOfCard A.card hA K ρ)

theorem liftMarg_def {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ)
    (A : Finset (Fin n)) (hA : A.card ≤ k) : liftMarg K ρ A hA =
      liftSubset (A.orderEmbOfFin rfl).toEmbedding (marginalOfCard A.card hA K ρ) := rfl

theorem isHermitian_liftMarg {k n : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) (A : Finset (Fin n))
    (hA : A.card ≤ k) : (liftMarg K ρ A hA).IsHermitian :=
  IsHermitian.liftSubset _ (isHermitian_marginalOfCard A.card hA hK hρ)

theorem isSupportedOn_liftMarg {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) (A : Finset (Fin n)) (hA : A.card ≤ k) :
    IsSupportedOn A (liftMarg K ρ A hA) := by
  rw [liftMarg_def]; convert isSupportedOn_liftSubset (A.orderEmbOfFin rfl).toEmbedding _
  exact (Finset.image_orderEmbOfFin_univ A rfl).symm

theorem liftMarg_univ {k r : ℕ} (hcard : (Finset.univ : Finset (Fin r)).card ≤ k)
    (hr : r ≤ k) (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    liftMarg K ρ (Finset.univ : Finset (Fin r)) hcard = marginalOfCard r hr K ρ := by
  have hc : (Finset.univ : Finset (Fin r)).card = r := by simp
  rw [liftMarg_def, liftSubset_orderEmb_eq (Finset.univ : Finset (Fin r)) hc rfl hc hcard hr K ρ,
    liftSubset_univ_orderEmb]

/-- **Marginal contraction compatibility for `liftMarg`**: inserting a site `x ∉ B` leaves
`(liftMarg K ρ · * M * ρ^{⊗ n}).trace` unchanged whenever `K` is permutation-invariant,
`Tr[ρ] = 1`, and `M` is supported outside `{x}`. -/
theorem trace_liftMarg_insert_mul_kroneckerPower {k n : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) {B : Finset (Fin n)} {x : Fin n} (hxB : x ∉ B)
    (hBx : (insert x B).card ≤ k) {T : Finset (Fin n)} (hxT : x ∉ T)
    {M : Matrix (Fin n → d) (Fin n → d) ℂ} (hM : IsSupportedOn T M) :
    (liftMarg K ρ (insert x B) hBx * M * ρ.kroneckerPower (Fin n)).trace =
      (liftMarg K ρ B (Nat.le_trans (Finset.card_le_card (Finset.subset_insert x B)) hBx) *
        M * ρ.kroneckerPower (Fin n)).trace := by
  let eB : Fin B.card ↪ Fin n := (B.orderEmbOfFin rfl).toEmbedding
  have hx_range : x ∉ Set.range eB := fun ⟨i, hi⟩ ↦ hxB (hi ▸ Finset.orderEmbOfFin_mem B rfl i)
  have hcard : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hxB
  have hBx' : B.card + 1 ≤ k := hcard ▸ hBx
  have hlift_eq : liftMarg K ρ (insert x B) hBx =
      liftSubset (snocEmb eB x hx_range) (marginalOfCard (B.card + 1) hBx' K ρ) := by
    rw [liftMarg_def, liftSubset_orderEmb_eq (insert x B) hcard rfl hcard hBx hBx' K ρ]
    refine liftSubset_congr_range ?_ (isPermInvariant_marginalOfCard (B.card + 1) hBx' hK ρ)
    rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin, range_snocEmb]
    ext j; simp only [Finset.mem_coe, Finset.mem_insert, Set.mem_insert_iff, Set.mem_range]
    refine ⟨?_, fun h ↦ h.elim Or.inl
      (fun ⟨i, hi⟩ ↦ Or.inr (hi ▸ Finset.orderEmbOfFin_mem B rfl i))⟩
    rintro (rfl | hj); · exact Or.inl rfl
    have hr : (B : Set (Fin n)) = Set.range eB := by rw [← Finset.range_orderEmbOfFin B rfl]; rfl
    exact Or.inr (Set.mem_range.mp (hr ▸ Finset.mem_coe.mpr hj))
  rw [hlift_eq, trace_liftSubset_snoc_mul_kroneckerPower eB hx_range _ hxT hM hρ,
    marginalKernel_one_marginalOfCard hBx' K ρ]; rfl

end MarginalRestriction

section HoeffdingProjections

/-! ### Centered Hoeffding Terms `hoeffdingTerm` and `r`-Copy Projections `hoeffdingProj` -/

variable {d : Type*} [Fintype d] [DecidableEq d]

omit [Fintype d] in
private lemma isSupportedOn_zero {n : ℕ} (S : Finset (Fin n)) : IsSupportedOn (d := d) S 0 :=
  ⟨0, fun _ _ ↦ by simp⟩

omit [Fintype d] in
private lemma isSupportedOn_smul {n : ℕ} {S : Finset (Fin n)} (c : ℂ)
    {A : Matrix (Fin n → d) (Fin n → d) ℂ} (hA : IsSupportedOn S A) : IsSupportedOn S (c • A) :=
  let ⟨MA, hMA⟩ := hA
  ⟨c • MA, fun x y ↦ by simp only [Matrix.smul_apply, hMA, smul_eq_mul]; split_ifs <;> simp⟩

omit [Fintype d] in
private lemma isSupportedOn_sum {n : ℕ} {ι : Type*} (s : Finset ι) (S : Finset (Fin n))
    (f : ι → Matrix (Fin n → d) (Fin n → d) ℂ) (hf : ∀ i ∈ s, IsSupportedOn S (f i)) :
    IsSupportedOn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isSupportedOn_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; obtain ⟨MA, hMA⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨MB, hMB⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨MA + MB, fun x y ↦ by simp only [Matrix.add_apply, hMA, hMB]; split_ifs <;> simp⟩

omit [Fintype d] in
theorem submatrix_funZero_smul_one (c : ℂ) :
    (c • (1 : Matrix d d ℂ)).submatrix (fun u : Fin 1 → d ↦ u 0) (fun u : Fin 1 → d ↦ u 0) =
      c • (1 : Matrix (Fin 1 → d) (Fin 1 → d) ℂ) := by
  ext u v; simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases huv : u 0 = v 0
  · simp [show u = v from funext fun i ↦ (Subsingleton.elim i 0).symm ▸ huv]
  · simp [show u ≠ v from fun h ↦ huv (congrFun h 0), huv]

/-- Centered Hoeffding projection term `H_{k, S}` on subset `S ⊆ Fin n` (`S.card ≤ k`):
`∑_{A ⊆ S} (-1)^{|S| - |A|} liftMarg K ρ A`. -/
def hoeffdingTerm {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ)
    (S : Finset (Fin n)) (_ : S.card ≤ k) : Matrix (Fin n → d) (Fin n → d) ℂ :=
  ∑ A ∈ S.powerset,
    if hA : A.card ≤ k then (-1 : ℂ) ^ (S.card - A.card) • liftMarg K ρ A hA else 0

theorem hoeffdingTerm_def {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ)
    (S : Finset (Fin n)) (hk : S.card ≤ k) :
    hoeffdingTerm K ρ S hk = ∑ A ∈ S.powerset,
      if hA : A.card ≤ k then (-1 : ℂ) ^ (S.card - A.card) • liftMarg K ρ A hA else 0 := rfl

/-- Canonical `r`-copy centered Hoeffding projection kernel `H_{k, r}^{sym}` (`r ≤ k`). -/
def hoeffdingProj {k : ℕ} (r : ℕ) (hr : r ≤ k)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    Matrix (Fin r → d) (Fin r → d) ℂ := hoeffdingTerm K ρ Finset.univ (by simpa using hr)

theorem hoeffdingProj_def {k : ℕ} (r : ℕ) (hr : r ≤ k)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    hoeffdingProj r hr K ρ = hoeffdingTerm K ρ Finset.univ (by simpa using hr) := rfl

theorem isSupportedOn_hoeffdingTerm {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) (S : Finset (Fin n)) (hk : S.card ≤ k) :
    IsSupportedOn S (hoeffdingTerm K ρ S hk) := by
  rw [hoeffdingTerm_def]; refine isSupportedOn_sum S.powerset S _ fun A hA ↦ ?_
  split_ifs with hAc
  · exact isSupportedOn_smul _ (isSupportedOn_mono (Finset.mem_powerset.mp hA)
      (isSupportedOn_liftMarg K ρ A hAc))
  · exact isSupportedOn_zero S

theorem isHermitian_hoeffdingTerm {k n : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian)
    (S : Finset (Fin n)) (hk : S.card ≤ k) : (hoeffdingTerm K ρ S hk).IsHermitian := by
  rw [hoeffdingTerm_def, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_; split_ifs with hAc
  · rw [Matrix.conjTranspose_smul, show star ((-1 : ℂ) ^ (S.card - A.card)) =
      (-1 : ℂ) ^ (S.card - A.card) by simp, (isHermitian_liftMarg hK hρ A hAc).eq]
  · simp

theorem isHermitian_hoeffdingProj {k r : ℕ} (hr : r ≤ k)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) : (hoeffdingProj r hr K ρ).IsHermitian :=
  isHermitian_hoeffdingTerm hK hρ Finset.univ (by simpa using hr)

theorem isPermInvariant_hoeffdingProj {k r : ℕ} (hr : r ≤ k)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : IsPermInvariant K) (ρ : Matrix d d ℂ) :
    IsPermInvariant (hoeffdingProj r hr K ρ) := by
  classical
  intro π; rw [hoeffdingProj_def, hoeffdingTerm_def]
  simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
  let act : Finset (Fin r) ≃ Finset (Fin r) :=
    ⟨fun A ↦ A.image (fun i ↦ π⁻¹ i), fun A ↦ A.image (fun i ↦ π i),
      fun A ↦ by ext i; simp, fun A ↦ by ext i; simp⟩
  refine (Finset.sum_congr rfl fun A _ ↦ ?_).trans (Equiv.sum_comp act fun A ↦ _)
  have hAcard : (act A).card = A.card := Finset.card_image_of_injective A π⁻¹.injective
  by_cases hA : A.card ≤ k
  · have hA' : (act A).card ≤ k := hAcard ▸ hA
    simp only [hA, hAcard, ↓reduceDIte, Matrix.mul_smul, Matrix.smul_mul]; congr 1
    rw [liftMarg_def, liftMarg_def, ← Matrix.mul_assoc ((permMatrix (d := d) π)ᴴ),
      permMatrix_inv_conj_liftSubset, liftSubset_orderEmb_eq (act A) hAcard rfl hAcard hA' hA K ρ]
    refine liftSubset_congr_range ?_ (isPermInvariant_marginalOfCard A.card hA hK ρ)
    rw [RelEmbedding.coe_toEmbedding, Finset.range_orderEmbOfFin,
      show act A = A.image (fun i ↦ π⁻¹ i) from rfl, Finset.coe_image,
      Function.Embedding.coe_trans, Set.range_comp, RelEmbedding.coe_toEmbedding,
      Finset.range_orderEmbOfFin]; rfl
  · simp [hA, show ¬(act A).card ≤ k from fun h ↦ hA (hAcard ▸ h)]

omit [Fintype d] in
private lemma liftSubset_sum {a b : ℕ} {ι : Type*} (e : Fin a ↪ Fin b) (s : Finset ι)
    (f : ι → Matrix (Fin a → d) (Fin a → d) ℂ) :
    liftSubset e (∑ i ∈ s, f i) = ∑ i ∈ s, liftSubset e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, liftSubset_add, ih, Finset.sum_insert hx]

theorem hoeffdingTerm_eq_liftSubset_hoeffdingProj {k n : ℕ}
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) (S : Finset (Fin n))
    (hk : S.card ≤ k) : hoeffdingTerm K ρ S hk =
      liftSubset (S.orderEmbOfFin rfl).toEmbedding (hoeffdingProj S.card hk K ρ) := by
  classical
  let eS : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
  rw [hoeffdingTerm_def, hoeffdingProj_def, hoeffdingTerm_def, liftSubset_sum]; symm
  refine Finset.sum_nbij' (fun B ↦ B.image eS)
    (fun A ↦ Finset.univ.filter fun i : Fin S.card ↦ eS i ∈ A)
    (fun B _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact Finset.orderEmbOfFin_mem S rfl i)
    (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)) (fun B _ ↦ by ext i; simp)
    (fun A hA ↦ by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ?_⟩
      obtain ⟨i, hi⟩ : x ∈ Set.range eS := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_powerset.mp hA hx
      exact ⟨i, hi ▸ hx, hi⟩) fun B _ ↦ ?_
  let A := B.image eS
  have hcard' : (B.image eS).card = B.card := Finset.card_image_of_injective B eS.injective
  have hB_le : B.card ≤ k := (Finset.card_le_univ B).trans (by simpa using hk)
  have hA_le : A.card ≤ k := hcard' ▸ hB_le
  rw [dite_eq_left hB_le, dite_eq_left (hA_le : (B.image eS).card ≤ k)]
  simp only [liftSubset_smul, Finset.card_univ, Fintype.card_fin]; congr 1; · rw [hcard']
  simp only [liftMarg_def, liftSubset_trans]
  have hord : ((B.orderEmbOfFin rfl).trans eS) = A.orderEmbOfFin hcard' :=
    Finset.orderEmbOfFin_unique' hcard' fun i ↦
      Finset.mem_image_of_mem eS (Finset.orderEmbOfFin_mem B rfl i)
  rw [show (B.orderEmbOfFin rfl).toEmbedding.trans eS.toEmbedding =
    ((B.orderEmbOfFin rfl).trans eS).toEmbedding from rfl, congrArg RelEmbedding.toEmbedding hord]
  exact (liftSubset_orderEmb_eq A hcard' rfl hcard' hA_le hB_le K ρ).symm

theorem hoeffdingTerm_empty_trace {k n : ℕ} (K : Matrix (Fin k → d) (Fin k → d) ℂ)
    (ρ : Matrix d d ℂ) : hoeffdingTerm K ρ (∅ : Finset (Fin n)) (Nat.zero_le k) =
      (K * ρ.kroneckerPower (Fin k)).trace • (1 : Matrix (Fin n → d) (Fin n → d) ℂ) := by
  rw [hoeffdingTerm_def K ρ ∅ (by simp), Finset.powerset_empty, Finset.sum_singleton]
  simp only [Finset.card_empty, Nat.zero_le, ↓reduceDIte, Nat.sub_zero, pow_zero, one_smul,
    liftMarg_def, marginalOfCard_zero_trace, liftSubset_smul, liftSubset_one]

theorem hoeffdingTerm_empty {k n : ℕ} {K : Matrix (Fin k → d) (Fin k → d) ℂ}
    (hK : K.IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    hoeffdingTerm K ρ (∅ : Finset (Fin n)) (Nat.zero_le k) =
      (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • (1 : Matrix (Fin n → d) (Fin n → d) ℂ) := by
  rw [hoeffdingTerm_empty_trace, trace_mul_eq_ofReal_qExpect
    (by rw [kroneckerPower_eq_piKronecker]; exact Matrix.IsHermitian.piKronecker fun _ ↦ hρ) hK]

theorem hoeffdingProj_one {k m : ℕ} (hkm : k = m + 1)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) : hoeffdingProj 1 (by omega) K ρ =
      (firstMarginalKernel (hkm ▸ K) ρ -
        (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1).submatrix
        (fun u : Fin 1 → d ↦ u 0) (fun u : Fin 1 → d ↦ u 0) := by
  have hk0 : (∅ : Finset (Fin 1)).card ≤ k := Nat.zero_le k
  have hk1 : (Finset.univ : Finset (Fin 1)).card ≤ k := by simp; omega
  rw [hoeffdingProj_def, hoeffdingTerm_def,
    show (Finset.univ : Finset (Fin 1)).powerset = {∅, Finset.univ} from by decide,
    Finset.sum_pair (by decide), dite_eq_left hk0, dite_eq_left hk1,
    liftMarg_def K ρ ∅ hk0,
    liftSubset_orderEmb_eq (∅ : Finset (Fin 1)) Finset.card_empty rfl Finset.card_empty hk0
      (Nat.zero_le k) K ρ,
    liftMarg_univ hk1 (by omega) K ρ,
    show (Finset.univ : Finset (Fin 1)).card - (∅ : Finset (Fin 1)).card = 1 from rfl,
    Nat.sub_self, pow_one, pow_zero, neg_smul, one_smul, one_smul]
  rw [marginalOfCard_zero hK hρ, liftSubset_smul, liftSubset_one, marginalOfCard_one hkm K ρ,
    add_comm, ← sub_eq_add_neg]
  have hsub : (firstMarginalKernel (hkm ▸ K) ρ -
      (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1).submatrix
        (fun u : Fin 1 → d ↦ u 0) (fun u : Fin 1 → d ↦ u 0) =
      (firstMarginalKernel (hkm ▸ K) ρ).submatrix
          (fun u : Fin 1 → d ↦ u 0) (fun u : Fin 1 → d ↦ u 0) -
        ((qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • (1 : Matrix d d ℂ)).submatrix
          (fun u : Fin 1 → d ↦ u 0) (fun u : Fin 1 → d ↦ u 0) := rfl
  rw [hsub, submatrix_funZero_smul_one]

end HoeffdingProjections

section MobiusUStat

/-! ### Subset Möbius Inversion and U-Statistic Hoeffding Decomposition -/

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma sum_powerset_neg_one_pow_card {α : Type*} [DecidableEq α] (U : Finset α) :
    (∑ C ∈ U.powerset, (-1 : ℂ) ^ C.card) = if U = ∅ then 1 else 0 := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert x U hx ih =>
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty x U),
      Finset.powerset_insert, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        let ⟨B, _, hB⟩ := Finset.mem_image.mp h2
        hx (Finset.mem_powerset.mp h1 (hB ▸ Finset.mem_insert_self x B))),
      Finset.sum_image fun A hA B hB hab ↦ by
        simpa [Finset.erase_insert (fun h ↦ hx (Finset.mem_powerset.mp hA h)),
          Finset.erase_insert (fun h ↦ hx (Finset.mem_powerset.mp hB h))] using
          congrArg (·.erase x) hab,
      show (∑ C ∈ U.powerset, (-1 : ℂ) ^ (insert x C).card) =
          -∑ C ∈ U.powerset, (-1 : ℂ) ^ C.card from by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun C hC ↦ ?_
        rw [Finset.card_insert_of_notMem (fun h ↦ hx (Finset.mem_powerset.mp hC h)),
          pow_succ]; ring, add_neg_cancel]

/-- **Subset Möbius inversion**: any `k`-copy kernel `K` lifted onto `e : Fin k ↪o Fin n` expands
as the sum of centered Hoeffding projections over all subsets `S ⊆ range e`. -/
theorem liftSubset_eq_sum_hoeffdingTerm {k n : ℕ} (e : Fin k ↪o Fin n)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) : liftSubset e.toEmbedding K =
      ∑ S ∈ (Finset.univ.image e).powerset,
        if hS : S.card ≤ k then hoeffdingTerm K ρ S hS else 0 := by
  classical
  let T : Finset (Fin n) := Finset.univ.image e
  have hTcard : T.card = k := by
    rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  have hsplit : (∑ S ∈ T.powerset, if hS : S.card ≤ k then hoeffdingTerm K ρ S hS else 0) =
      ∑ A ∈ T.powerset, if hA : A.card ≤ k then (∑ S ∈ T.powerset.filter (A ⊆ ·),
        (-1 : ℂ) ^ (S.card - A.card)) • liftMarg K ρ A hA else 0 := by
    trans ∑ S ∈ T.powerset, ∑ A ∈ T.powerset, if A ⊆ S then (if hA : A.card ≤ k then
        (-1 : ℂ) ^ (S.card - A.card) • liftMarg K ρ A hA else 0) else 0
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [dite_eq_left ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans_eq hTcard),
        hoeffdingTerm_def, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext A; simp only [Finset.mem_powerset,
        Finset.mem_filter]
      exact ⟨fun hAS ↦ ⟨hAS.trans (Finset.mem_powerset.mp hS), hAS⟩, fun h ↦ h.2⟩
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hAc : A.card ≤ k := (Finset.card_le_card (Finset.mem_powerset.mp hA)).trans_eq hTcard
      simp only [hAc, ↓reduceDIte, Finset.sum_filter, Finset.sum_smul]
      exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> simp
  have hinner (A : Finset (Fin n)) (hA : A ∈ T.powerset) : (∑ S ∈ T.powerset.filter (A ⊆ ·),
      (-1 : ℂ) ^ (S.card - A.card)) = if A = T then 1 else 0 := by
    have hAT : A ⊆ T := Finset.mem_powerset.mp hA
    have hbij : (∑ S ∈ T.powerset.filter (A ⊆ ·), (-1 : ℂ) ^ (S.card - A.card)) =
        ∑ C ∈ (T \ A).powerset, (-1 : ℂ) ^ C.card := Finset.sum_nbij' (· \ A) (A ∪ ·)
      (fun S hS ↦ Finset.mem_powerset.mpr <| Finset.sdiff_subset_sdiff
        (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1) subset_rfl)
      (fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr <| Finset.union_subset hAT
        ((Finset.mem_powerset.mp hC).trans Finset.sdiff_subset), Finset.subset_union_left⟩)
      (fun S hS ↦ Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2)
      (fun C hC ↦ Finset.union_sdiff_cancel_left
        (disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hC)))
      (fun S hS ↦ by rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2])
    rw [hbij, sum_powerset_neg_one_pow_card]
    have heq : T \ A = ∅ ↔ A = T := by
      rw [Finset.sdiff_eq_empty_iff_subset]; exact ⟨fun hTA ↦ le_antisymm hAT hTA, (· ▸ subset_rfl)⟩
    by_cases h : A = T <;> simp [h, heq]
  rw [hsplit, Finset.sum_eq_single T (fun A hA hAT ↦ by
      simp [(Finset.card_le_card (Finset.mem_powerset.mp hA)).trans_eq hTcard, hinner A hA, hAT])
    (fun h ↦ False.elim (h (Finset.mem_powerset.mpr subset_rfl)))]
  simp only [hTcard.le, ↓reduceDIte, hinner T (Finset.mem_powerset.mpr subset_rfl), ↓reduceIte,
    one_smul]
  have hord : e = T.orderEmbOfFin hTcard :=
    Finset.orderEmbOfFin_unique' hTcard fun i ↦ Finset.mem_image_of_mem e (Finset.mem_univ i)
  rw [liftMarg_def, liftSubset_orderEmb_eq T hTcard rfl hTcard hTcard.le (le_refl k) K ρ,
    marginalOfCard_self, ← hord]

private lemma card_filter_powersetCard_superset {n r k : ℕ} {S : Finset (Fin n)} (hSr : S.card = r)
    (hrk : r ≤ k) : ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (S ⊆ ·)).card =
      Nat.choose (n - r) (k - r) := by
  have heq : ((Finset.univ : Finset (Fin n)).powersetCard k |>.filter (S ⊆ ·)) =
      ((Finset.univ \ S).powersetCard (k - r)).image (S ∪ ·) := by
    ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image]
    exact ⟨fun ⟨hTk, hST⟩ ↦ ⟨T \ S, ⟨fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
        (Finset.mem_sdiff.mp hx).2⟩, by rw [Finset.card_sdiff_of_subset hST, hTk, hSr]⟩,
        Finset.union_sdiff_of_subset hST⟩, fun ⟨U, ⟨hUsub, hUcard⟩, hTU⟩ ↦ hTU ▸ ⟨by
        rw [Finset.card_union_of_disjoint (disjoint_sdiff_self_right.mono_right hUsub), hSr, hUcard,
          Nat.add_sub_of_le hrk], Finset.subset_union_left⟩⟩
  rw [heq, Finset.card_image_of_injOn fun U₁ hU₁ U₂ hU₂ heqU ↦ by
      simpa [Finset.union_sdiff_cancel_left (disjoint_sdiff_self_right.mono_right
          (Finset.mem_powersetCard.mp hU₁).1), Finset.union_sdiff_cancel_left
          (disjoint_sdiff_self_right.mono_right (Finset.mem_powersetCard.mp hU₂).1)] using
        congrArg (· \ S) heqU,
    Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin, hSr]

private lemma sum_subtype_card_eq_powersetCard {α : Type*} [AddCommMonoid α] (n r : ℕ)
    (f : (S : Finset (Fin n)) → S.card = r → α) :
    (∑ S : {S : Finset (Fin n) // S.card = r}, f S.1 S.2) = ∑ S ∈ (Finset.univ :
      Finset (Fin n)).powersetCard r, if hS : S.card = r then f S hS else 0 := by
  let s := (Finset.univ : Finset (Fin n)).powersetCard r
  let g : Finset (Fin n) → α := fun S ↦ if hS : S.card = r then f S hS else 0
  let eSub : {S : Finset (Fin n) // S.card = r} ≃ ↥s :=
    ⟨fun S ↦ ⟨S.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, S.2⟩⟩,
      fun S ↦ ⟨S.1, (Finset.mem_powersetCard.mp S.2).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (Fintype.sum_equiv eSub _ (fun S : ↥s ↦ g S.1) fun S ↦ by simp [eSub, g, S.2]).trans
    (Finset.sum_coe_sort s g)

private lemma sum_powerset_Icc_biUnion {α : Type*} [AddCommMonoid α] (n a b : ℕ)
    (f : Finset (Fin n) → α) (hf : ∀ S : Finset (Fin n), ¬(a ≤ S.card ∧ S.card ≤ b) → f S = 0) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S) =
      ∑ r ∈ Finset.Icc a b, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, f S := by
  have hfilt : (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, f S) = ∑ S ∈ (Finset.univ :
      Finset (Fin n)).powerset.filter (fun S ↦ a ≤ S.card ∧ S.card ≤ b), f S := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : a ≤ S.card ∧ S.card ≤ b <;> simp [h, hf S]
  have hpow : (Finset.univ : Finset (Fin n)).powerset.filter (fun S ↦ a ≤ S.card ∧ S.card ≤ b) =
      (Finset.Icc a b).biUnion fun r ↦ (Finset.univ : Finset (Fin n)).powersetCard r := by
    ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard]
    exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨r, hr, hSr⟩ ↦ hSr ▸ hr⟩
  rw [hfilt, hpow, Finset.sum_biUnion fun r₁ _ r₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)]

private lemma sum_hoeffdingTerm_powersetCard_eq {k n r : ℕ} (hrk : r ≤ k)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        if hS : S.card ≤ k then hoeffdingTerm K ρ S hS else 0) =
      ∑ S : {S : Finset (Fin n) // S.card = r},
        liftSubset (S.1.orderEmbOfFin S.2).toEmbedding (hoeffdingProj r hrk K ρ) := by
  rw [sum_subtype_card_eq_powersetCard n r
    (fun S hS ↦ liftSubset (S.orderEmbOfFin hS).toEmbedding (hoeffdingProj r hrk K ρ))]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSr : S.card = r := (Finset.mem_powersetCard.mp hS).2
  have hSk : S.card ≤ k := hSr ▸ hrk; simp only [hSr, hrk, ↓reduceDIte]
  rw [hoeffdingTerm_eq_liftSubset_hoeffdingProj K ρ S hSk]; cases hSr; rfl

omit [Fintype d] in
private lemma uStat_one_zero (n : ℕ) : uStat n (1 : Matrix (Fin 0 → d) (Fin 0 → d) ℂ) = 1 := by
  have : Unique (Fin 0 ↪o Fin n) := ⟨⟨(∅ : Finset (Fin n)).orderEmbOfFin Finset.card_empty⟩,
    fun _ ↦ DFunLike.ext _ _ fun i ↦ Fin.elim0 i⟩
  rw [uStat_def, Fintype.sum_unique, Nat.choose_zero_right, Nat.cast_one, inv_one, one_smul,
    liftSubset_one]

theorem uStat_eq_sum_hoeffdingTerm {k n : ℕ} (hkn : k ≤ n)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    uStat n K = ∑ r ∈ Finset.Icc 0 k, if r ≤ k then
      ((Nat.choose k r : ℂ) / (Nat.choose n r : ℂ)) •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          if hS : S.card ≤ k then hoeffdingTerm K ρ S hS else 0 else 0 := by
  classical
  rw [uStat_eq_sum_powersetCard,
    sum_subtype_card_eq_powersetCard n k (fun S hS ↦ liftSubset (S.orderEmbOfFin hS).toEmbedding K)]
  have hswap : (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k, if hT : T.card = k then
        liftSubset (T.orderEmbOfFin hT).toEmbedding K else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, if hS : S.card ≤ k then
        (Nat.choose (n - S.card) (k - S.card) : ℂ) • hoeffdingTerm K ρ S hS else 0 := by
    trans ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          if S ⊆ T then (if hS : S.card ≤ k then hoeffdingTerm K ρ S hS else 0) else 0
    · refine Finset.sum_congr rfl fun T hT ↦ ?_
      have hTc : T.card = k := (Finset.mem_powersetCard.mp hT).2; simp only [hTc, ↓reduceDIte]
      rw [← Finset.sum_filter, show (Finset.univ : Finset (Fin n)).powerset.filter (· ⊆ T) =
        T.powerset from by ext S; simp [Finset.mem_powerset, Finset.mem_filter]]
      simpa [Finset.image_orderEmbOfFin_univ T hTc] using
        liftSubset_eq_sum_hoeffdingTerm (T.orderEmbOfFin hTc) K ρ
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hSc : S.card ≤ k
      · simp only [hSc, ↓reduceDIte, ← Finset.sum_filter, Finset.sum_const,
          card_filter_powersetCard_superset rfl hSc, Nat.cast_smul_eq_nsmul ℂ]
      · simp [hSc]
  rw [hswap, sum_powerset_Icc_biUnion n 0 k _ (fun S hS ↦ by
    have hnc : ¬S.card ≤ k := fun hk ↦ hS ⟨Nat.zero_le _, hk⟩; simp [hnc]), Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2; simp only [hrk, ↓reduceIte]
  have hgroup : (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, if hS : S.card ≤ k then
        (Nat.choose (n - S.card) (k - S.card) : ℂ) • hoeffdingTerm K ρ S hS else 0) =
      (Nat.choose (n - r) (k - r) : ℂ) • ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        if hS : S.card ≤ k then hoeffdingTerm K ρ S hS else 0 := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    simp [(Finset.mem_powersetCard.mp hS).2, hrk]
  rw [hgroup, smul_smul]; congr 1
  have hmul : (Nat.choose (n - r) (k - r) : ℂ) * (Nat.choose n r : ℂ) =
      (Nat.choose n k : ℂ) * (Nat.choose k r : ℂ) := by
    exact_mod_cast (by rw [mul_comm (Nat.choose (n - r) (k - r)), Nat.choose_mul hrk])
  rw [inv_mul_eq_div, div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne')
    (Nat.cast_ne_zero.mpr (Nat.choose_pos (hrk.trans hkn)).ne'), hmul, mul_comm]

/-- **Exact U-statistic Hoeffding decomposition**: `uStat n K` decomposes into a linear combination
of lower-order U-statistics of `hoeffdingProj r`. -/
theorem uStat_eq_sum_hoeffdingProj {k n : ℕ} (hkn : k ≤ n)
    (K : Matrix (Fin k → d) (Fin k → d) ℂ) (ρ : Matrix d d ℂ) :
    uStat n K = ∑ r ∈ Finset.Icc 0 k,
      if hr : r ≤ k then (Nat.choose k r : ℂ) • uStat n (hoeffdingProj r hr K ρ) else 0 := by
  rw [uStat_eq_sum_hoeffdingTerm hkn K ρ]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2; simp only [hrk, ↓reduceIte, ↓reduceDIte]
  rw [uStat_eq_sum_powersetCard, sum_hoeffdingTerm_powersetCard_eq hrk, smul_smul, ← div_eq_mul_inv]

/-- Centered U-statistic Hoeffding decomposition starting at `r = 1`. -/
theorem uStat_sub_qExpect_eq_sum_hoeffdingProj {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    uStat n K - (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1 = ∑ r ∈ Finset.Icc 1 k,
      if hr : r ≤ k then (Nat.choose k r : ℂ) • uStat n (hoeffdingProj r hr K ρ) else 0 := by
  rw [uStat_eq_sum_hoeffdingProj hkn K ρ, show Finset.Icc 0 k = insert 0 (Finset.Icc 1 k) from by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  have hproj0 : hoeffdingProj 0 (Nat.zero_le k) K ρ =
      (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1 := by
    rw [hoeffdingProj_def, hoeffdingTerm_def,
      show (Finset.univ : Finset (Fin 0)).powerset = {∅} from by decide, Finset.sum_singleton]
    simp only [Finset.card_empty, Nat.zero_le, ↓reduceDIte, Finset.card_univ, Fintype.card_fin,
      Nat.sub_zero, pow_zero, one_smul, liftMarg_def]
    change liftSubset _ (marginalOfCard 0 (Nat.zero_le k) K ρ) = _
    rw [marginalOfCard_zero hK hρ, liftSubset_smul, liftSubset_one]
  simp only [Nat.zero_le, ↓reduceDIte, Nat.choose_zero_right, Nat.cast_one, one_smul, hproj0,
    uStat_smul, uStat_one_zero n, add_sub_cancel_left]

theorem uStat_sub_qExpect_eq_sum_hoeffdingTerm {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsHermitian) :
    uStat n K - (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1 = ∑ r ∈ Finset.Icc 1 k,
      if r ≤ k then ((Nat.choose k r : ℂ) / (Nat.choose n r : ℂ)) •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
          if hS : S.card ≤ k then hoeffdingTerm K ρ S hS else 0 else 0 := by
  rw [uStat_sub_qExpect_eq_sum_hoeffdingProj hk1 hkn hK hρ]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2; simp only [hrk, ↓reduceDIte, ↓reduceIte]
  rw [uStat_eq_sum_powersetCard, ← sum_hoeffdingTerm_powersetCard_eq hrk, smul_smul,
    ← div_eq_mul_inv]

end MobiusUStat

section HoeffdingVariance

/-! ### Mutual Orthogonality and Exact Quantum Hoeffding Variance Decomposition -/

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma sum_powerset_insert_erase {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (S : Finset α) {x : α} (hx : x ∈ S) (f : Finset α → M) :
    (∑ A ∈ S.powerset, f A) = ∑ B ∈ (S.erase x).powerset, (f B + f (insert x B)) := by
  have hxE : x ∉ S.erase x := Finset.notMem_erase x S
  conv_lhs => rw [← Finset.insert_erase hx, Finset.powerset_insert]
  rw [Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
    let ⟨B, _, hB⟩ := Finset.mem_image.mp h2
    hxE (Finset.mem_powerset.mp h1 (hB ▸ Finset.mem_insert_self x B))),
    Finset.sum_image fun A hA B hB hab ↦ by
      simpa [Finset.erase_insert (fun h ↦ hxE (Finset.mem_powerset.mp hA h)),
        Finset.erase_insert (fun h ↦ hxE (Finset.mem_powerset.mp hB h))] using
        congrArg (·.erase x) hab, ← Finset.sum_add_distrib]

private lemma trace_hoeffdingTerm_mul_supported_mul_kroneckerPower_eq_zero {k n : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) {S : Finset (Fin n)} (hS : S.card ≤ k)
    {T : Finset (Fin n)} {x : Fin n} (hxS : x ∈ S) (hxT : x ∉ T)
    {M : Matrix (Fin n → d) (Fin n → d) ℂ} (hM : IsSupportedOn T M) :
    (hoeffdingTerm K ρ S hS * M * ρ.kroneckerPower (Fin n)).trace = 0 := by
  rw [hoeffdingTerm_def, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum,
    sum_powerset_insert_erase S hxS]
  refine Finset.sum_eq_zero fun B hB ↦ ?_
  have hBS : B ⊆ S.erase x := Finset.mem_powerset.mp hB
  have hxB : x ∉ B := fun h ↦ Finset.notMem_erase x S (hBS h)
  have hIns : insert x B ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨hxS, hBS.trans (Finset.erase_subset x S)⟩
  have hBk : B.card ≤ k := (Finset.card_le_card (hBS.trans (Finset.erase_subset x S))).trans hS
  have hIk : (insert x B).card ≤ k := (Finset.card_le_card hIns).trans hS
  have hcard_ins : (insert x B).card = B.card + 1 := Finset.card_insert_of_notMem hxB
  have hlt : B.card < S.card := by have := Finset.card_le_card hIns; omega
  simp only [hBk, hIk, ↓reduceDIte, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [trace_liftMarg_insert_mul_kroneckerPower hK hρ hxB hIk hxT hM,
    show S.card - B.card = (S.card - (insert x B).card) + 1 by omega, pow_succ]; ring

/-- **Zero mean of nonempty Hoeffding projections**: `Tr[H_{k, S} ρ^{⊗ n}] = 0` for `S.Nonempty`.
-/
theorem trace_kroneckerPower_mul_hoeffdingTerm_eq_zero {k n : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) {S : Finset (Fin n)} (hk : S.card ≤ k)
    (hS : S.Nonempty) : (hoeffdingTerm K ρ S hk * ρ.kroneckerPower (Fin n)).trace = 0 := by
  obtain ⟨x, hx⟩ := hS
  simpa using trace_hoeffdingTerm_mul_supported_mul_kroneckerPower_eq_zero hK hρ hk hx
    (Finset.notMem_empty x) (isSupportedOn_one ∅)

theorem qExpect_hoeffdingProj_eq_zero {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK : IsPermInvariant K)
    {ρ : Matrix d d ℂ} (hρ : ρ.trace = 1) :
    qExpect (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hrk K ρ) = 0 := by
  rw [qExpect_def, hoeffdingProj_def, trace_kroneckerPower_mul_hoeffdingTerm_eq_zero hK hρ _
    ⟨⟨0, hr1⟩, Finset.mem_univ _⟩]; simp

/-- **Mutual orthogonality of centered Hoeffding terms**: for distinct `S₁ ≠ S₂`,
`Tr[(H_{k, S₁} H_{k, S₂}) ρ^{⊗ n}] = 0`. -/
theorem trace_kroneckerPower_mul_hoeffdingTerm_mul_eq_zero {k n : ℕ}
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK_perm : IsPermInvariant K)
    (hK_herm : K.IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    {S₁ S₂ : Finset (Fin n)} (hS₁ : S₁.card ≤ k) (hS₂ : S₂.card ≤ k) (hne : S₁ ≠ S₂) :
    ((hoeffdingTerm K ρ S₁ hS₁ * hoeffdingTerm K ρ S₂ hS₂) * ρ.kroneckerPower (Fin n)).trace =
      0 := by
  obtain ⟨x, hx⟩ := Finset.symmDiff_nonempty.mpr hne
  rcases Finset.mem_symmDiff.mp hx with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩
  · exact trace_hoeffdingTerm_mul_supported_mul_kroneckerPower_eq_zero hK_perm hρ.trace hS₁ hx1 hx2
      (isSupportedOn_hoeffdingTerm K ρ S₂ hS₂)
  · have hswap := trace_hoeffdingTerm_mul_supported_mul_kroneckerPower_eq_zero hK_perm hρ.trace hS₂
      hx2 hx1 (isSupportedOn_hoeffdingTerm K ρ S₁ hS₁)
    have hconj : star (((hoeffdingTerm K ρ S₂ hS₂ * hoeffdingTerm K ρ S₁ hS₁) *
        ρ.kroneckerPower (Fin n)).trace) = ((hoeffdingTerm K ρ S₁ hS₁ * hoeffdingTerm K ρ S₂ hS₂) *
          ρ.kroneckerPower (Fin n)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        (isHermitian_hoeffdingTerm hK_herm hρ.isHermitian S₁ hS₁).eq,
        (isHermitian_hoeffdingTerm hK_herm hρ.isHermitian S₂ hS₂).eq,
        (kroneckerPower_isDensityMatrix hρ (m := n)).isHermitian.eq, Matrix.trace_mul_comm]
    rw [← hconj, hswap, star_zero]

/-- **Exact quantum Hoeffding variance decomposition** (`\cite[Lemma 6.4]{GB2010}`):
for `1 ≤ k ≤ n`,
`Var_{ρ^{⊗ n}}(U_{n, k}) = ∑_{r=1}^k binom(k,r)^2 binom(n,r)^{-1} Var_{ρ^{⊗ r}}(H_{k,r}^{sym})`. -/
theorem qVar_uStat_eq_sum_hoeffdingProj {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK_perm : IsPermInvariant K)
    (hK_herm : K.IsHermitian) {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    qVar (ρ.kroneckerPower (Fin n)) (uStat n K) =
      ∑ r ∈ Finset.Icc 1 k, if hr : r ≤ k then
        ((Nat.choose k r : ℝ) ^ 2 / (Nat.choose n r : ℝ)) *
          qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hr K ρ) else 0 := by
  have hρn : (ρ.kroneckerPower (Fin n)).IsDensityMatrix := kroneckerPower_isDensityMatrix hρ
  rw [show qVar (ρ.kroneckerPower (Fin n)) (uStat n K) = qExpect (ρ.kroneckerPower (Fin n))
      ((uStat n K - (qExpect (ρ.kroneckerPower (Fin k)) K : ℂ) • 1) ^ 2) from by
        rw [qVar_eq_qExpect_sub_sq hρn, qExpect_uStat hkn hρ.trace K]; congr 2,
    uStat_sub_qExpect_eq_sum_hoeffdingTerm hk1 hkn hK_herm hρ.isHermitian]
  let termS (S : Finset (Fin n)) : Matrix (Fin n → d) (Fin n → d) ℂ :=
    if hS : 1 ≤ S.card ∧ S.card ≤ k then
      ((Nat.choose k S.card : ℂ) / (Nat.choose n S.card : ℂ)) • hoeffdingTerm K ρ S hS.2 else 0
  have hsum_S : (∑ r ∈ Finset.Icc 1 k, if r ≤ k then ((Nat.choose k r : ℂ) / (Nat.choose n r : ℂ)) •
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, if hS : S.card ≤ k then
          hoeffdingTerm K ρ S hS else 0 else 0) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, termS S := by
    rw [sum_powerset_Icc_biUnion n 1 k termS (fun S hS ↦ dite_eq_right_iff.mpr fun h ↦ absurd h hS)]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1; have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
    simp only [hrk, ↓reduceIte, Finset.smul_sum]; refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hSr : S.card = r := (Finset.mem_powersetCard.mp hS).2; dsimp only [termS]
    rw [dite_eq_left (hSr ▸ hrk : S.card ≤ k), dite_eq_left (⟨hSr ▸ hr1, hSr ▸ hrk⟩ :
      1 ≤ S.card ∧ S.card ≤ k)]; congr 1; rw [hSr]
  rw [hsum_S, qExpect_def, sq, Finset.sum_mul, Finset.sum_mul]
  have hdiag (S₁ : Finset (Fin n)) : ((termS S₁ * ∑ S₂ ∈ (Finset.univ : Finset (Fin n)).powerset,
        termS S₂) * ρ.kroneckerPower (Fin n)).trace =
      (termS S₁ ^ 2 * ρ.kroneckerPower (Fin n)).trace := by
    rw [Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum, Finset.sum_eq_single S₁]
    · rw [sq]
    · intro S₂ _ hne; dsimp only [termS]; split_ifs with h1 h2
      · simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
          trace_kroneckerPower_mul_hoeffdingTerm_mul_eq_zero hK_perm hK_herm hρ h1.2 h2.2 hne.symm,
          mul_zero]
      all_goals simp
    · exact fun hS₁ ↦ False.elim (hS₁ (Finset.mem_powerset.mpr (Finset.subset_univ _)))
  rw [Matrix.trace_sum]; simp_rw [hdiag, map_sum]
  have hterm_val (r : ℕ) (hr1 : 1 ≤ r) (hrk : r ≤ k) (S : Finset (Fin n)) (hSr : S.card = r) :
      RCLike.re (termS S ^ 2 * ρ.kroneckerPower (Fin n)).trace = ((Nat.choose k r : ℝ) ^ 2 /
        (Nat.choose n r : ℝ) ^ 2) * qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hrk K ρ) := by
    cases hSr; have hS : 1 ≤ S.card ∧ S.card ≤ k := ⟨hr1, hrk⟩
    rw [show termS S = ((Nat.choose k S.card : ℂ) / (Nat.choose n S.card : ℂ)) •
        hoeffdingTerm K ρ S hS.2 from by dsimp only [termS]; exact dite_eq_left hS,
      smul_pow, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      show (((Nat.choose k S.card : ℂ) / (Nat.choose n S.card : ℂ)) ^ 2) =
        (((Nat.choose k S.card : ℝ) ^ 2 / (Nat.choose n S.card : ℝ) ^ 2 : ℝ) : ℂ) by
          push_cast; ring, RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    congr 1; rw [hoeffdingTerm_eq_liftSubset_hoeffdingProj K ρ S hS.2, sq, liftSubset_mul,
      kroneckerPower_eq_piKronecker, trace_liftSubset_mul_piKronecker,
      Finset.prod_eq_one fun (_ : {j : Fin n // j ∉ Set.range (S.orderEmbOfFin rfl).toEmbedding})
        _ ↦ hρ.trace, mul_one,
      show ((fun _ : Fin n ↦ ρ) ∘ ⇑(S.orderEmbOfFin rfl).toEmbedding) = fun _ ↦ ρ from rfl,
      ← kroneckerPower_eq_piKronecker, ← sq, ← RCLike.re_eq_complex_re, ← qExpect_def, qVar_def,
      qExpect_hoeffdingProj_eq_zero hr1 hrk hK_perm hρ.trace, sq, zero_pow two_ne_zero, sub_zero]
  rw [sum_powerset_Icc_biUnion n 1 k _
    (fun S hS ↦ by dsimp only [termS]; rw [dite_eq_right_iff.mpr fun h ↦ absurd h hS]; simp)]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1; have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
  simp only [hrk, ↓reduceDIte]
  rw [Finset.sum_congr rfl fun S hS ↦ hterm_val r hr1 hrk S (Finset.mem_powersetCard.mp hS).2,
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos (hrk.trans hkn)).ne']

end HoeffdingVariance

section AsymptoticLeadingVariance

/-! ### Asymptotic Leading Variance (`\eqref{eq:hoeffding_decomp_var}`,
`\eqref{eq:grad_marg_connection}`) -/

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem qVar_kroneckerPower_one_submatrix (ρ M : Matrix d d ℂ) : qVar (ρ.kroneckerPower (Fin 1))
      (M.submatrix (fun u : Fin 1 → d ↦ u 0) (fun u : Fin 1 → d ↦ u 0)) = qVar ρ M := by
  let e : (Fin 1 → d) ≃ d := Equiv.funUnique (Fin 1) d
  have htr_sub (A B : Matrix d d ℂ) :
      (A.submatrix e e * B.submatrix e e).trace = (A * B).trace := by
    rw [Matrix.submatrix_mul_equiv A B e e e]; simp only [Matrix.trace, Matrix.diag_apply,
      Matrix.submatrix_apply]; exact Equiv.sum_comp e fun a ↦ (A * B) a a
  rw [show (fun u : Fin 1 → d ↦ u 0) = e from rfl, show ρ.kroneckerPower (Fin 1) =
      ρ.submatrix e e from by ext u v; simp [Matrix.kroneckerPower_apply, e],
    qVar_def, qVar_def, qExpect_def, qExpect_def, qExpect_def, qExpect_def, sq, sq,
    Matrix.submatrix_mul_equiv M M e e e, htr_sub (M * M) ρ, htr_sub M ρ]; simp only [sq]

omit [Fintype d] [DecidableEq d] in
theorem ofReal_smul_eq_complex_smul {α : Type*} (c : ℝ) (M : Matrix α α ℂ) :
    (c • M) = (c : ℂ) • M := by ext i j; simp [Complex.real_smul]

private lemma inv_choose_le_of_le {m s n : ℕ} (hm1 : 1 ≤ m) (hms : m ≤ s) (hsn : s ≤ n) :
    (Nat.choose n s : ℝ)⁻¹ ≤ ((m : ℝ) ^ m * (Nat.factorial s : ℝ)) / (n : ℝ) ^ m := by
  have hdesc_ge : Nat.descFactorial n m ≤ Nat.descFactorial n s := by
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
    exact Finset.prod_le_prod_of_subset_of_one_le (Finset.range_mono hms)
      fun i hi _ ↦ Nat.sub_pos_of_lt ((Finset.mem_range.mp hi).trans_le hsn)
  have hprod_nat : n ^ m ≤ m ^ m * Nat.descFactorial n m := by
    rw [show n ^ m = ∏ _ ∈ Finset.range m, n by simp, Nat.descFactorial_eq_prod_range,
      show m ^ m = ∏ _ ∈ Finset.range m, m by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi; rcases m with _ | m'; · omega
    have h1 : 1 ≤ n - m' := by omega
    calc n ≤ (m' + 1) * (n - m') := by nlinarith [Nat.sub_add_cancel (by omega : m' ≤ n)]
      _ ≤ (m' + 1) * (n - i) := Nat.mul_le_mul_left (m' + 1) (by omega)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (hm1.trans (hms.trans hsn))
  have hchoose_pos : (0 : ℝ) < Nat.choose n s := by exact_mod_cast Nat.choose_pos hsn
  have hchoose_ge : (n : ℝ) ^ m ≤
      (m : ℝ) ^ m * (Nat.factorial s : ℝ) * (Nat.choose n s : ℝ) := by
    have hdesc : (Nat.descFactorial n s : ℝ) = (Nat.factorial s : ℝ) * (Nat.choose n s : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n s
    calc (n : ℝ) ^ m ≤ (m : ℝ) ^ m * (Nat.descFactorial n m : ℝ) := by exact_mod_cast hprod_nat
      _ ≤ (m : ℝ) ^ m * (Nat.descFactorial n s : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hdesc_ge) (by positivity)
      _ = (m : ℝ) ^ m * (Nat.factorial s : ℝ) * (Nat.choose n s : ℝ) := by rw [hdesc]; ring
  rw [inv_eq_one_div, div_le_div_iff₀ hchoose_pos (by positivity)]; linarith

theorem sum_Icc_hoeffdingProj_mul_nonneg (k m : ℕ) (c : ℕ → ℝ) (hc : ∀ r, 0 ≤ c r)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK_herm : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) : 0 ≤ ∑ r ∈ Finset.Icc m k, if hr : r ≤ k then
      c r * qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hr K ρ) else 0 :=
  Finset.sum_nonneg fun r _ ↦ by
    split_ifs with hr
    · exact mul_nonneg (hc r) (qVar_nonneg (kroneckerPower_isDensityMatrix hρ)
        (isHermitian_hoeffdingProj hr hK_herm hρ.isHermitian))
    · exact le_rfl

theorem sum_Icc_hoeffdingProj_le {k m n : ℕ} (hm1 : 1 ≤ m) (hkn : k ≤ n)
    {K : Matrix (Fin k → d) (Fin k → d) ℂ} (hK_herm : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    (∑ r ∈ Finset.Icc m k, if hr : r ≤ k then ((Nat.choose k r : ℝ) ^ 2 / (Nat.choose n r : ℝ)) *
        qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hr K ρ) else 0) ≤
      (∑ r ∈ Finset.Icc m k, if hr : r ≤ k then ((m : ℝ) ^ m * (Nat.factorial r : ℝ) *
        (Nat.choose k r : ℝ) ^ 2) * qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hr K ρ)
          else 0) / (n : ℝ) ^ m := by
  rw [Finset.sum_div]; refine Finset.sum_le_sum fun r hr ↦ ?_
  have hmr : m ≤ r := (Finset.mem_Icc.mp hr).1; have hrk : r ≤ k := (Finset.mem_Icc.mp hr).2
  simp only [hrk, ↓reduceDIte]
  have hvar0 := qVar_nonneg (kroneckerPower_isDensityMatrix hρ)
    (isHermitian_hoeffdingProj hrk hK_herm hρ.isHermitian)
  have hinv := inv_choose_le_of_le hm1 hmr (hrk.trans hkn)
  rw [mul_div_right_comm]; refine mul_le_mul_of_nonneg_right ?_ hvar0
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc (Nat.choose k r : ℝ) ^ 2 * (Nat.choose n r : ℝ)⁻¹
      ≤ (Nat.choose k r : ℝ) ^ 2 * (((m : ℝ) ^ m * (Nat.factorial r : ℝ)) * ((n : ℝ) ^ m)⁻¹) :=
        mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hinv) (sq_nonneg _)
    _ = ((m : ℝ) ^ m * (Nat.factorial r : ℝ) * (Nat.choose k r : ℝ) ^ 2) * ((n : ℝ) ^ m)⁻¹ := by
        ring

theorem tendsto_pow_mul_of_abs_sub_le {f : ℕ → ℝ} {L C : ℝ} {r N : ℕ}
    (hle : ∀ n : ℕ, max N 1 ≤ n → |f n - (1 / (n : ℝ) ^ r) * L| ≤ C / (n : ℝ) ^ (r + 1)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ r * f n) atTop (𝓝 L) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      L - C / (n : ℝ) ≤ (n : ℝ) ^ r * f n ∧ (n : ℝ) ^ r * f n ≤ L + C / (n : ℝ) := by
    refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by have := (le_max_right N 1).trans hn; omega)
    have hmul : |(n : ℝ) ^ r * f n - L| ≤ C / (n : ℝ) := by
      rw [show (n : ℝ) ^ r * f n - L = (n : ℝ) ^ r * (f n - (1 / (n : ℝ) ^ r) * L) from by
            field_simp [hn_pos.ne'], abs_mul, abs_of_pos (pow_pos hn_pos r)]
      calc (n : ℝ) ^ r * |f n - (1 / (n : ℝ) ^ r) * L| ≤ (n : ℝ) ^ r * (C / (n : ℝ) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_left (hle n hn) (pow_nonneg hn_pos.le r)
        _ = C / (n : ℝ) := by rw [pow_succ]; field_simp [hn_pos.ne']
    rcases abs_le.mp hmul with ⟨hl, hr⟩; exact ⟨by linarith, by linarith⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ?_ ?_ (hbound.mono fun _ h ↦ h.1)
    (hbound.mono fun _ h ↦ h.2)
  · simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat C)
  · simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat C)

/-- Explicit `O(1 / n^2)` upper bound for `\eqref{eq:hoeffding_decomp_var}` on `uStat n K`. -/
theorem qVar_uStat_sub_firstMarginal_le {m : ℕ}
    {K : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ}
    (hK_perm : IsPermInvariant K) (hK_herm : K.IsHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, m + 1 ≤ n →
      |qVar (ρ.kroneckerPower (Fin n)) (uStat n K) -
        (1 / (n : ℝ)) * qVar ρ ((m + 1 : ℂ) • firstMarginalKernel K ρ)| ≤ C / (n : ℝ) ^ 2 := by
  let C : ℝ := ∑ r ∈ Finset.Icc 2 (m + 1), if hr : r ≤ m + 1 then
      ((2 : ℝ) ^ 2 * (Nat.factorial r : ℝ) * (Nat.choose (m + 1) r : ℝ) ^ 2) *
        qVar (ρ.kroneckerPower (Fin r)) (hoeffdingProj r hr K ρ) else 0
  refine ⟨C, sum_Icc_hoeffdingProj_mul_nonneg (m + 1) 2 _ (fun _ ↦ by positivity) hK_herm hρ,
    fun n hn ↦ ?_⟩
  rw [qVar_uStat_eq_sum_hoeffdingProj (by omega : 1 ≤ m + 1) hn hK_perm hK_herm hρ,
    show Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) from by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]
  have hlead : (if hr : (1 : ℕ) ≤ m + 1 then ((Nat.choose (m + 1) 1 : ℝ) ^ 2 /
        (Nat.choose n 1 : ℝ)) * qVar (ρ.kroneckerPower (Fin 1)) (hoeffdingProj 1 hr K ρ) else 0) =
      (1 / (n : ℝ)) * qVar ρ ((m + 1 : ℂ) • firstMarginalKernel K ρ) := by
    have h1 : (1 : ℕ) ≤ m + 1 := by omega
    simp only [h1, ↓reduceDIte, Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
    rw [hoeffdingProj_one rfl hK_herm hρ.isHermitian, qVar_kroneckerPower_one_submatrix,
      ← ofReal_smul_eq_complex_smul (qExpect (ρ.kroneckerPower (Fin (m + 1))) K),
      qVar_sub_smul_one hρ.trace, show (m + 1 : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_smul_eq_complex_smul, qVar_smul_real]; push_cast; ring
  rw [hlead, add_sub_cancel_left, abs_of_nonneg
    (sum_Icc_hoeffdingProj_mul_nonneg (m + 1) 2 _ (fun _ ↦ by positivity) hK_herm hρ)]
  exact sum_Icc_hoeffdingProj_le (m := 2) (by omega) hn hK_herm hρ

/-- Asymptotic leading variance limit for quantum U-statistics (`\eqref{eq:hoeffding_decomp_var}`).
-/
theorem tendsto_mul_qVar_uStat {m : ℕ} {K : Matrix (Fin (m + 1) → d) (Fin (m + 1) → d) ℂ}
    (hK_perm : IsPermInvariant K) (hK_herm : K.IsHermitian) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (uStat n K)) atTop
      (𝓝 (qVar ρ ((m + 1 : ℂ) • firstMarginalKernel K ρ))) := by
  obtain ⟨C, _, hle⟩ := qVar_uStat_sub_firstMarginal_le hK_perm hK_herm hρ
  simpa using tendsto_pow_mul_of_abs_sub_le (C := C) (r := 1) (N := m + 1)
    fun n hn ↦ by simpa using hle n ((le_max_left _ _).trans hn)

theorem polyPaddingShift_im_eq_zero [Nonempty d] {m : ℕ} {P : InterleavedPoly d}
    (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) : (polyPaddingShift P ρ).im = 0 := by
  have hm := firstMarginalKernel_genericSymKernel hdeg hP hρ htr
  have h1 : (((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ)).IsHermitian := by
    rw [show (m + 1 : ℂ) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      ← ofReal_smul_eq_complex_smul]
    exact (IsHermitian.firstMarginalKernel (matrix_eqRec_isHermitian hdeg
      (isHermitian_genericSymKernel P)) hρ).smul (IsSelfAdjoint.all _)
  have hshift : (polyPaddingShift P ρ • (1 : Matrix d d ℂ)).IsHermitian := by
    rw [show polyPaddingShift P ρ • (1 : Matrix d d ℂ) =
      ((m + 1 : ℂ) • firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ) - polyGrad P ρ by
        rw [hm]; abel]
    exact h1.sub (isHermitian_polyGrad_of_isRealOnHermitian hP hρ)
  have hii := congrFun (congrFun hshift.eq (Classical.arbitrary d)) (Classical.arbitrary d)
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, mul_one, Complex.star_def] at hii
  exact Complex.conj_eq_iff_im.mp hii

private lemma qExpect_genericSymKernel_cast {m : ℕ} {P : InterleavedPoly d}
    (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian) {σ : Matrix d d ℂ}
    (hσ : σ.IsDensityMatrix) : qExpect (σ.kroneckerPower (Fin (m + 1)))
      (hdeg ▸ genericSymKernel P) = RCLike.re (evalPoly P σ) := by
  rcases P with ⟨c₀, k, terms, deg_le⟩; dsimp at hdeg; subst hdeg
  exact qExpect_genericSymKernel hP hσ.isHermitian hσ.trace

private lemma qVar_firstMarginal_eq_polyGrad [Nonempty d] {m : ℕ} {P : InterleavedPoly d}
    (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian) {ρ : Matrix d d ℂ}
    (hρ : ρ.IsDensityMatrix) : qVar ρ ((m + 1 : ℂ) • firstMarginalKernel
      (hdeg ▸ genericSymKernel P) ρ) = qVar ρ (polyGrad P ρ) := by
  have hm := firstMarginalKernel_genericSymKernel hdeg hP hρ.isHermitian hρ.trace
  have hc : polyPaddingShift P ρ = ((polyPaddingShift P ρ).re : ℂ) :=
    Complex.ext rfl (polyPaddingShift_im_eq_zero hdeg hP hρ.isHermitian hρ.trace)
  rw [hm, hc, ← ofReal_smul_eq_complex_smul, qVar_add_smul_one hρ.trace]

private lemma permInvariant_eq_uStat_genericSymKernel [Nonempty d] {m n : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    (hn : m + 1 ≤ n) {O_n : Matrix (Fin n → d) (Fin n → d) ℂ} (hO_herm : O_n.IsHermitian)
    (hO_perm : IsPermInvariant O_n) (hO_unb : ∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
      qExpect (σ.kroneckerPower (Fin n)) O_n = RCLike.re (evalPoly P σ)) :
    O_n = uStat n (hdeg ▸ genericSymKernel P) :=
  eq_uStat_of_isPermInvariant_of_unbiased_qExpect hn (fun σ ↦ RCLike.re (evalPoly P σ))
    (matrix_eqRec_isHermitian hdeg (isHermitian_genericSymKernel P))
    (matrix_eqRec_isPermInvariant hdeg (isPermInvariant_genericSymKernel P))
    (fun _ hσ ↦ qExpect_genericSymKernel_cast hdeg hP hσ) hO_herm hO_perm hO_unb

/-- Leading-order asymptotic variance identity `\eqref{eq:implication1}` /
`\eqref{eq:hoeffding_decomp_var}` for arbitrary unbiased permutation-invariant `n`-copy estimators
of `evalPoly P`. -/
theorem qVar_permInvariant_eq_firstMarginal_add_O_inv_sq [Nonempty d] {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, m + 1 ≤ n → ∀ O_n : Matrix (Fin n → d) (Fin n → d) ℂ,
      O_n.IsHermitian → IsPermInvariant O_n → (∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
        qExpect (σ.kroneckerPower (Fin n)) O_n = RCLike.re (evalPoly P σ)) →
      |qVar (ρ.kroneckerPower (Fin n)) O_n - (1 / (n : ℝ)) * qVar ρ ((m + 1 : ℂ) •
        firstMarginalKernel (hdeg ▸ genericSymKernel P) ρ)| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hle⟩ := qVar_uStat_sub_firstMarginal_le
    (matrix_eqRec_isPermInvariant hdeg (isPermInvariant_genericSymKernel P))
    (matrix_eqRec_isHermitian hdeg (isHermitian_genericSymKernel P)) hρ
  exact ⟨C, hC, fun n hn O_n hO_herm hO_perm hO_unb ↦ by
    rw [permInvariant_eq_uStat_genericSymKernel hdeg hP hn hO_herm hO_perm hO_unb]; exact hle n hn⟩

/-- **Equations `\eqref{eq:grad_marg_connection}` and `\eqref{eq:implication2}`**: any unbiased
permutation-invariant `n`-copy Hermitian estimator `O_n` of `evalPoly P` satisfies
`Var_{ρ^{⊗ n}}(O_n) = n⁻¹ Var_ρ(∇f(ρ)) + O(n⁻²)`. -/
theorem qVar_permInvariant_eq_grad_add_O_inv_sq [Nonempty d] {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, m + 1 ≤ n → ∀ O_n : Matrix (Fin n → d) (Fin n → d) ℂ,
      O_n.IsHermitian → IsPermInvariant O_n → (∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
        qExpect (σ.kroneckerPower (Fin n)) O_n = RCLike.re (evalPoly P σ)) →
      |qVar (ρ.kroneckerPower (Fin n)) O_n -
        (1 / (n : ℝ)) * qVar ρ (polyGrad P ρ)| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C, hC, hle⟩ := qVar_permInvariant_eq_firstMarginal_add_O_inv_sq hdeg hP hρ
  exact ⟨C, hC, fun n hn O_n hO_herm hO_perm hO_unb ↦ by
    rw [← qVar_firstMarginal_eq_polyGrad hdeg hP hρ]; exact hle n hn O_n hO_herm hO_perm hO_unb⟩

/-- Asymptotic leading variance limit `lim_{n → ∞} n Var_{ρ^{⊗ n}}(O_n) = Var_ρ(∇f(ρ))`. -/
theorem tendsto_mul_qVar_permInvariant_eq_qVar_polyGrad [Nonempty d] {m : ℕ}
    {P : InterleavedPoly d} (hdeg : P.maxDeg = m + 1) (hP : P.IsRealOnHermitian)
    {ρ : Matrix d d ℂ} (hρ : ρ.IsDensityMatrix)
    (O : (n : ℕ) → Matrix (Fin n → d) (Fin n → d) ℂ)
    (hO_herm : ∀ n, m + 1 ≤ n → (O n).IsHermitian)
    (hO_perm : ∀ n, m + 1 ≤ n → IsPermInvariant (O n))
    (hO_unb : ∀ n, m + 1 ≤ n → ∀ σ : Matrix d d ℂ, σ.IsDensityMatrix →
      qExpect (σ.kroneckerPower (Fin n)) (O n) = RCLike.re (evalPoly P σ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (O n)) atTop
      (𝓝 (qVar ρ (polyGrad P ρ))) := by
  have heq : (fun n : ℕ ↦ (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (O n)) =ᶠ[atTop]
      fun n : ℕ ↦ (n : ℝ) * qVar (ρ.kroneckerPower (Fin n)) (uStat n (hdeg ▸ genericSymKernel P)) :=
    eventually_atTop.mpr ⟨m + 1, fun n hn ↦ by
      dsimp only; rw [permInvariant_eq_uStat_genericSymKernel hdeg hP hn (hO_herm n hn)
        (hO_perm n hn) (hO_unb n hn)]⟩
  rw [← qVar_firstMarginal_eq_polyGrad hdeg hP hρ]
  exact (tendsto_mul_qVar_uStat
    (matrix_eqRec_isPermInvariant hdeg (isPermInvariant_genericSymKernel P))
    (matrix_eqRec_isHermitian hdeg (isHermitian_genericSymKernel P)) hρ).congr' heq.symm

end AsymptoticLeadingVariance

end Papers.arxiv_2609_08745
