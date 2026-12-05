module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2608_29756.StirlingRuns

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Commute
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Formal Noncommutative Power Series Algebra for PRHS

This module constructs the completed associative noncommutative formal power series algebra
`FormalNoncommSeries R ι` ($R\langle\langle \mathcal{L}_\gamma : \gamma \in \Omega \rangle\rangle$)
introduced in Appendix A (`main.tex:393-410`) of `arXiv:2608.29756`:

- Cauchy word-splitting product, `Ring` and `Algebra R` structures, degree filtration `InDegreeGe`
  ($\mathds{A}_{\ge n}$ with
  $\mathds{A}_{\ge a}\cdot\mathds{A}_{\ge b} \subseteq \mathds{A}_{\ge a+b}$),
  and order-$M$ congruence `ModEqDeg` ($\equiv \pmod{\mathds{A}_{\ge M+1}}$).
- Single-letter generators `gen`, weighted generator `weightedGen`, single-generator embedding
  `embedGen`, formal exponential `formalExp`, word evolution operator `wordExp` (`eq:E_alpha`),
  and the order-$M$ sampling condition `IsOrderMScheme` (`eq:kth_order_constraint`).
- Reusable power-series exponential `expPS` and word-product expansion lemmas shared by the
  existence proof (Theorem 1) and the $\ell_1$-norm bound (Appendix B).
-/

public section

namespace Papers.arxiv_2608_29756

open Finset BigOperators

/-! ### Formal Noncommutative Power Series Algebra `𝔸` -/

/-- The completed associative noncommutative formal power series algebra
`R⟨⟨L_γ : γ ∈ ι⟩⟩` (`main.tex:400`), represented by its word-coefficient map `List ι → R`. -/
@[ext]
structure FormalNoncommSeries (R : Type*) (ι : Type*) where
  /-- Coefficient of the monomial word `w` (read left-to-right). -/
  coeff : List ι → R

namespace FormalNoncommSeries

variable {R : Type*} {ι : Type*}

instance [Zero R] : Zero (FormalNoncommSeries R ι) :=
  ⟨⟨fun _ ↦ 0⟩⟩

instance [Add R] : Add (FormalNoncommSeries R ι) :=
  ⟨fun f g ↦ ⟨fun w ↦ f.coeff w + g.coeff w⟩⟩

instance [Neg R] : Neg (FormalNoncommSeries R ι) :=
  ⟨fun f ↦ ⟨fun w ↦ -f.coeff w⟩⟩

instance [Sub R] : Sub (FormalNoncommSeries R ι) :=
  ⟨fun f g ↦ ⟨fun w ↦ f.coeff w - g.coeff w⟩⟩

instance [SMul R R] : SMul R (FormalNoncommSeries R ι) :=
  ⟨fun r f ↦ ⟨fun w ↦ r • f.coeff w⟩⟩

instance [Zero R] [One R] : One (FormalNoncommSeries R ι) :=
  ⟨⟨fun w ↦ if w = [] then 1 else 0⟩⟩

instance [Semiring R] : Mul (FormalNoncommSeries R ι) :=
  ⟨fun f g ↦ ⟨fun w ↦ ∑ k ∈ range (w.length + 1), f.coeff (w.take k) * g.coeff (w.drop k)⟩⟩

@[simp]
theorem coeff_zero [Zero R] (w : List ι) : (0 : FormalNoncommSeries R ι).coeff w = 0 := by
  rfl

@[simp]
theorem coeff_add [Add R] (f g : FormalNoncommSeries R ι) (w : List ι) :
    (f + g).coeff w = f.coeff w + g.coeff w := by
  rfl

@[simp]
theorem coeff_neg [Neg R] (f : FormalNoncommSeries R ι) (w : List ι) :
    (-f).coeff w = -f.coeff w := by
  rfl

@[simp]
theorem coeff_sub [Sub R] (f g : FormalNoncommSeries R ι) (w : List ι) :
    (f - g).coeff w = f.coeff w - g.coeff w := by
  rfl

@[simp]
theorem coeff_smul [CommSemiring R] (r : R) (f : FormalNoncommSeries R ι) (w : List ι) :
    (r • f).coeff w = r * f.coeff w := by
  rfl

@[simp]
theorem coeff_one [Zero R] [One R] (w : List ι) :
    (1 : FormalNoncommSeries R ι).coeff w = if w = [] then 1 else 0 := by
  rfl

theorem coeff_mul [Semiring R] (f g : FormalNoncommSeries R ι) (w : List ι) :
    (f * g).coeff w =
      ∑ k ∈ range (w.length + 1), f.coeff (w.take k) * g.coeff (w.drop k) := by
  rfl

instance [AddCommGroup R] : AddCommGroup (FormalNoncommSeries R ι) where
  add_assoc f g h := by ext w; exact add_assoc _ _ _
  zero_add f := by ext w; exact zero_add _
  add_zero f := by ext w; exact add_zero _
  nsmul n f := ⟨fun w ↦ n • f.coeff w⟩
  nsmul_zero f := by ext w; exact zero_nsmul _
  nsmul_succ n f := by ext w; exact succ_nsmul _ _
  zsmul := zsmulRec
  neg_add_cancel f := by ext w; exact neg_add_cancel _
  add_comm f g := by ext w; exact add_comm _ _
  sub_eq_add_neg f g := by ext w; exact sub_eq_add_neg _ _

private lemma coeff_mul_assoc [Ring R] (f g h : FormalNoncommSeries R ι) (w : List ι) :
    ((f * g) * h).coeff w = (f * (g * h)).coeff w := by
  simp only [coeff_mul, sum_mul, mul_sum]
  have hL :
      (∑ b ∈ range (w.length + 1), ∑ a ∈ range ((w.take b).length + 1),
        f.coeff ((w.take b).take a) * g.coeff ((w.take b).drop a) * h.coeff (w.drop b)) =
      ∑ p ∈ (range (w.length + 1)).sigma (fun b ↦ range (b + 1)),
        f.coeff (w.take p.2) * g.coeff ((w.drop p.2).take (p.1 - p.2)) * h.coeff (w.drop p.1) := by
    rw [sum_sigma]
    refine sum_congr rfl fun b hb ↦ ?_
    have hb_le : b ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp hb)
    rw [List.length_take_of_le hb_le]
    refine sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ b := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [List.take_take, Nat.min_eq_left ha_le, List.drop_take]
  have hR :
      (∑ a ∈ range (w.length + 1), ∑ d ∈ range ((w.drop a).length + 1),
        f.coeff (w.take a) * (g.coeff ((w.drop a).take d) * h.coeff ((w.drop a).drop d))) =
      ∑ p ∈ (range (w.length + 1)).sigma (fun b ↦ range (b + 1)),
        f.coeff (w.take p.2) * g.coeff ((w.drop p.2).take (p.1 - p.2)) * h.coeff (w.drop p.1) := by
    rw [sum_sigma']
    refine sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨a, d⟩ hp
      simp only [mem_sigma, mem_range, List.length_drop] at hp ⊢
      omega
    · rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ heq
      simp only [Sigma.mk.injEq] at heq
      rcases heq with ⟨h1, h2⟩
      have ha : a₁ = a₂ := by simpa using h2
      subst ha
      have hd : d₁ = d₂ := by omega
      subst hd
      rfl
    · rintro ⟨b, a⟩ hp
      simp only [mem_sigma, mem_range] at hp
      refine ⟨⟨a, b - a⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_range, List.length_drop]
        omega
      · exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp))
    · rintro ⟨a, d⟩ _
      simp only [List.drop_drop, Nat.add_sub_cancel_left, mul_assoc]
  rw [hL, hR]

instance [Ring R] : Ring (FormalNoncommSeries R ι) where
  left_distrib f g h := by
    ext w
    simp only [coeff_mul, coeff_add, mul_add, sum_add_distrib]
  right_distrib f g h := by
    ext w
    simp only [coeff_mul, coeff_add, add_mul, sum_add_distrib]
  zero_mul f := by ext w; simp [coeff_mul]
  mul_zero f := by ext w; simp [coeff_mul]
  mul_assoc f g h := by ext w; exact coeff_mul_assoc f g h w
  one_mul f := by
    ext w
    simp only [coeff_mul, coeff_one]
    rw [sum_eq_single 0]
    · simp
    · intro k hk hk0
      have hne : w.take k ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [List.length_take, List.length_nil] at hlen
        have hk' : k ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp hk)
        omega
      simp [hne]
    · intro h0; exact (h0 (mem_range.mpr (Nat.succ_pos _))).elim
  mul_one f := by
    ext w
    simp only [coeff_mul, coeff_one]
    rw [sum_eq_single w.length]
    · simp
    · intro k hk hne
      have hk_lt : k < w.length := by
        have hk_le := Nat.lt_succ_iff.mp (mem_range.mp hk)
        omega
      have hdrop : w.drop k ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [List.length_drop, List.length_nil] at hlen
        omega
      simp [hdrop]
    · intro h0; exact (h0 (mem_range.mpr (Nat.lt_succ_self _))).elim

/-- Scalar inclusion `R →+* FormalNoncommSeries R ι` placing a scalar on the empty word `[]`. -/
def C [Ring R] : R →+* FormalNoncommSeries R ι where
  toFun r := ⟨fun w ↦ if w = [] then r else 0⟩
  map_one' := rfl
  map_mul' r s := by
    ext w
    change (if w = [] then r * s else 0) =
      ∑ k ∈ range (w.length + 1),
        (if w.take k = [] then r else 0) * (if w.drop k = [] then s else 0)
    by_cases hw : w = []
    · subst hw; simp
    · simp only [hw, ↓reduceIte]
      symm
      refine sum_eq_zero fun k hk ↦ ?_
      by_cases hk0 : k = 0
      · subst hk0; simp [hw]
      · have hne : w.take k ≠ [] := by
          intro hnil
          have hlen := congrArg List.length hnil
          rw [List.length_take, List.length_nil] at hlen
          have hk_le := Nat.lt_succ_iff.mp (mem_range.mp hk)
          omega
        simp [hne]
  map_zero' := by ext w; change (if w = [] then (0 : R) else 0) = 0; simp
  map_add' r s := by
    ext w
    change (if w = [] then r + s else 0) = (if w = [] then r else 0) + (if w = [] then s else 0)
    by_cases hw : w = [] <;> simp [hw]

@[simp]
theorem coeff_C [Ring R] (r : R) (w : List ι) :
    (C r : FormalNoncommSeries R ι).coeff w = if w = [] then r else 0 := by
  rfl

theorem C_mul_eq_smul [CommRing R] (r : R) (f : FormalNoncommSeries R ι) :
    C r * f = r • f := by
  ext w
  simp only [coeff_mul, coeff_C, coeff_smul]
  rw [sum_eq_single 0]
  · simp
  · intro k hk hk0
    have hne : w.take k ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_take, List.length_nil] at hlen
      have hk_le := Nat.lt_succ_iff.mp (mem_range.mp hk)
      omega
    simp [hne]
  · intro h0; exact (h0 (mem_range.mpr (Nat.succ_pos _))).elim

theorem mul_C_eq_smul [CommRing R] (f : FormalNoncommSeries R ι) (r : R) :
    f * C r = r • f := by
  ext w
  simp only [coeff_mul, coeff_C, coeff_smul]
  rw [sum_eq_single w.length]
  · simp [mul_comm]
  · intro k hk hne
    have hk_lt : k < w.length := by
      have hk_le := Nat.lt_succ_iff.mp (mem_range.mp hk)
      omega
    have hdrop : w.drop k ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      rw [List.length_drop, List.length_nil] at hlen
      omega
    simp [hdrop]
  · intro h0; exact (h0 (mem_range.mpr (Nat.lt_succ_self _))).elim

instance [CommRing R] : Algebra R (FormalNoncommSeries R ι) where
  algebraMap := C
  commutes' r f := by rw [C_mul_eq_smul, mul_C_eq_smul]
  smul_def' r f := (C_mul_eq_smul r f).symm

@[simp]
theorem coeff_sum [AddCommGroup R] {κ : Type*} (s : Finset κ)
    (f : κ → FormalNoncommSeries R ι) (w : List ι) :
    (∑ i ∈ s, f i).coeff w = ∑ i ∈ s, (f i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [sum_insert ha, ih]

/-! ### Degree Filtration `𝔸_{≥ n}` and Congruence `ModEqDeg` -/

/-- The subspace/ideal `𝔸_{≥ n}` of formal series with zero coefficients on words of length `< n`
(`main.tex:400`). -/
def InDegreeGe [Zero R] (n : ℕ) (f : FormalNoncommSeries R ι) : Prop :=
  ∀ w : List ι, w.length < n → f.coeff w = 0

/-- Characterization of `InDegreeGe n f` via vanishing on words of length `< n`. -/
theorem inDegreeGe_iff [Zero R] {n : ℕ} {f : FormalNoncommSeries R ι} :
    InDegreeGe n f ↔ ∀ w : List ι, w.length < n → f.coeff w = 0 := by
  rfl

theorem inDegreeGe_zero [Zero R] (f : FormalNoncommSeries R ι) : InDegreeGe 0 f := by
  intro w hw; omega

theorem inDegreeGe_of_zero [Zero R] (n : ℕ) : InDegreeGe n (0 : FormalNoncommSeries R ι) :=
  fun _ _ ↦ rfl

theorem inDegreeGe_mono [Zero R] {m n : ℕ} (hmn : m ≤ n) {f : FormalNoncommSeries R ι}
    (hf : InDegreeGe n f) : InDegreeGe m f :=
  fun w hw ↦ hf w (lt_of_lt_of_le hw hmn)

theorem inDegreeGe_add [AddCommGroup R] {n : ℕ} {f g : FormalNoncommSeries R ι}
    (hf : InDegreeGe n f) (hg : InDegreeGe n g) : InDegreeGe n (f + g) := by
  intro w hw; rw [coeff_add, hf w hw, hg w hw, add_zero]

theorem inDegreeGe_sub [AddCommGroup R] {n : ℕ} {f g : FormalNoncommSeries R ι}
    (hf : InDegreeGe n f) (hg : InDegreeGe n g) : InDegreeGe n (f - g) := by
  intro w hw; rw [coeff_sub, hf w hw, hg w hw, sub_zero]

theorem inDegreeGe_smul [CommRing R] {n : ℕ} (r : R) {f : FormalNoncommSeries R ι}
    (hf : InDegreeGe n f) : InDegreeGe n (r • f) := by
  intro w hw; rw [coeff_smul, hf w hw, mul_zero]

theorem inDegreeGe_sum [AddCommGroup R] {n : ℕ} {κ : Type*} (s : Finset κ)
    {f : κ → FormalNoncommSeries R ι} (hf : ∀ i ∈ s, InDegreeGe n (f i)) :
    InDegreeGe n (∑ i ∈ s, f i) := by
  intro w hw
  rw [coeff_sum]
  exact sum_eq_zero fun i hi ↦ hf i hi w hw

/-- Multiplicative filtration law `𝔸_{≥ a} · 𝔸_{≥ b} ⊆ 𝔸_{≥ a + b}` (`main.tex:400`). -/
theorem inDegreeGe_mul [Ring R] {a b : ℕ} {f g : FormalNoncommSeries R ι}
    (hf : InDegreeGe a f) (hg : InDegreeGe b g) : InDegreeGe (a + b) (f * g) := by
  intro w hw
  rw [coeff_mul]
  refine sum_eq_zero fun k hk ↦ ?_
  have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp hk)
  by_cases hka : k < a
  · rw [hf (w.take k) (by rw [List.length_take_of_le hk_le]; exact hka), zero_mul]
  · rw [hg (w.drop k) (by rw [List.length_drop]; omega), mul_zero]

theorem inDegreeGe_pow [Ring R] {f : FormalNoncommSeries R ι} (hf : InDegreeGe 1 f) (k : ℕ) :
    InDegreeGe k (f ^ k) := by
  induction k with
  | zero => exact inDegreeGe_zero _
  | succ k ih =>
    rw [pow_succ]
    exact inDegreeGe_mul ih hf

/-- Congruence modulo `𝔸_{≥ M + 1}` (`main.tex:404-406`). -/
def ModEqDeg [AddCommGroup R] (M : ℕ) (f g : FormalNoncommSeries R ι) : Prop :=
  InDegreeGe (M + 1) (f - g)

theorem modEqDeg_iff [AddCommGroup R] {M : ℕ} {f g : FormalNoncommSeries R ι} :
    ModEqDeg M f g ↔ ∀ w : List ι, w.length ≤ M → f.coeff w = g.coeff w := by
  constructor
  · intro h w hw
    have h0 := h w (Nat.lt_succ_of_le hw)
    rw [coeff_sub] at h0
    exact sub_eq_zero.mp h0
  · intro h w hw
    rw [coeff_sub, h w (Nat.lt_succ_iff.mp hw), sub_self]

theorem modEqDeg_refl [AddCommGroup R] (M : ℕ) (f : FormalNoncommSeries R ι) :
    ModEqDeg M f f :=
  modEqDeg_iff.mpr fun _ _ ↦ rfl

theorem modEqDeg_symm [AddCommGroup R] {M : ℕ} {f g : FormalNoncommSeries R ι}
    (h : ModEqDeg M f g) : ModEqDeg M g f :=
  modEqDeg_iff.mpr fun w hw ↦ (modEqDeg_iff.mp h w hw).symm

theorem modEqDeg_trans [AddCommGroup R] {M : ℕ} {f g h : FormalNoncommSeries R ι}
    (h1 : ModEqDeg M f g) (h2 : ModEqDeg M g h) : ModEqDeg M f h :=
  modEqDeg_iff.mpr fun w hw ↦ (modEqDeg_iff.mp h1 w hw).trans (modEqDeg_iff.mp h2 w hw)

theorem modEqDeg_mul [Ring R] {M : ℕ} {f₁ f₂ g₁ g₂ : FormalNoncommSeries R ι}
    (hf : ModEqDeg M f₁ f₂) (hg : ModEqDeg M g₁ g₂) :
    ModEqDeg M (f₁ * g₁) (f₂ * g₂) := by
  have hdiff : f₁ * g₁ - f₂ * g₂ = (f₁ - f₂) * g₁ + f₂ * (g₁ - g₂) := by
    rw [sub_mul, mul_sub]
    abel
  unfold ModEqDeg
  rw [hdiff]
  refine inDegreeGe_add ?_ ?_
  · simpa using inDegreeGe_mul hf (inDegreeGe_zero g₁)
  · simpa using inDegreeGe_mul (inDegreeGe_zero f₂) hg

theorem modEqDeg_pow [Ring R] {M : ℕ} {f g : FormalNoncommSeries R ι}
    (h : ModEqDeg M f g) (k : ℕ) : ModEqDeg M (f ^ k) (g ^ k) := by
  induction k with
  | zero => exact modEqDeg_refl M 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact modEqDeg_mul ih h

/-! ### Generators, Formal Exponential, and `E_α` -/

/-- Single generator `ℒ_γ` in `𝔸 = ℝ⟨⟨ℒ_γ : γ ∈ ι⟩⟩` (`main.tex:393, 400`). -/
def gen [DecidableEq ι] (γ : ι) : FormalNoncommSeries ℝ ι :=
  ⟨fun w ↦ if w = [γ] then 1 else 0⟩

theorem coeff_gen [DecidableEq ι] (γ : ι) (w : List ι) :
    (gen γ).coeff w = if w = [γ] then 1 else 0 := by
  rfl

theorem inDegreeGe_gen [DecidableEq ι] (γ : ι) : InDegreeGe 1 (gen γ) := by
  intro w hw
  have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [coeff_gen, hnil]

/-- Weighted total generator `ℒ = ∑_{γ ∈ Ω} μ_γ ℒ_γ` (`main.tex:393`). -/
def weightedGen [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) : FormalNoncommSeries ℝ ι :=
  ∑ γ : ι, μ γ • gen γ

/-- Expansion of `weightedGen` as a sum over generators. -/
theorem weightedGen_eq_sum [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) :
    weightedGen μ = ∑ γ : ι, μ γ • gen γ := by
  rfl

theorem coeff_weightedGen [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (w : List ι) :
    (weightedGen μ).coeff w =
      match w with
      | [γ] => μ γ
      | _ => 0 := by
  unfold weightedGen
  rw [coeff_sum]
  cases w with
  | nil => simp [coeff_gen]
  | cons a rest =>
    cases rest with
    | nil =>
      rw [sum_eq_single a]
      · simp [coeff_gen]
      · intro b _ hba; simp [coeff_gen, Ne.symm hba]
      · intro ha; exact (ha (mem_univ a)).elim
    | cons b tl =>
      refine sum_eq_zero fun γ _ ↦ ?_
      rw [coeff_smul, coeff_gen]
      simp

theorem inDegreeGe_weightedGen [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) :
    InDegreeGe 1 (weightedGen μ) := by
  intro w hw
  have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [coeff_weightedGen, hnil]

/-- Exact word-coefficient formula for powers of `weightedGen μ`. -/
theorem coeff_weightedGen_pow [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (k : ℕ) (w : List ι) :
    ((weightedGen μ) ^ k).coeff w = if w.length = k then (w.map μ).prod else 0 := by
  induction k generalizing w with
  | zero =>
    rw [pow_zero, coeff_one]
    cases w <;> simp
  | succ k ih =>
    rw [pow_succ', coeff_mul]
    cases w with
    | nil =>
      simp [coeff_weightedGen]
    | cons a rest =>
      rw [sum_eq_single 1]
      · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          coeff_weightedGen, ih rest, List.length_cons, Nat.succ_inj, List.map_cons,
          List.prod_cons]
        split_ifs <;> ring
      · intro j hj hj1
        have hlen : (a :: rest).take j ≠ [a] → (weightedGen μ).coeff ((a :: rest).take j) = 0 := by
          cases j with
          | zero => simp [coeff_weightedGen]
          | succ j' =>
            cases j' with
            | zero => exact (hj1 rfl).elim
            | succ j'' =>
              cases rest with
              | nil =>
                simp only [List.length_cons, List.length_nil, mem_range] at hj
                omega
              | cons b tl =>
                simp [coeff_weightedGen]
        have hne : (a :: rest).take j ≠ [a] := by
          intro heq
          have hl := congrArg List.length heq
          rw [List.length_take_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))] at hl
          exact hj1 hl
        rw [hlen hne, zero_mul]
      · intro h1
        exact (h1 (mem_range.mpr (by simp))).elim

/-- Embedding `ℝ⟦X⟧ →ₐ[ℝ] 𝔸` sending `X ↦ gen γ`, used to evaluate single-generator scalar
power series such as `e^{ℒ_γ}` and `ln(1 + y e^{ℒ_γ})` (`main.tex:504`). -/
noncomputable def embedGen [DecidableEq ι] (γ : ι) :
    PowerSeries ℝ →ₐ[ℝ] FormalNoncommSeries ℝ ι where
  toFun p := ⟨fun w ↦ if w = List.replicate w.length γ then PowerSeries.coeff w.length p else 0⟩
  map_one' := by
    ext w
    cases w with
    | nil => simp
    | cons a tl =>
      simp only [coeff_one, List.cons_ne_nil, ↓reduceIte, PowerSeries.coeff_one,
        List.length_cons, Nat.succ_ne_zero, ite_self]
  map_mul' p q := by
    ext w
    change (if w = List.replicate w.length γ then PowerSeries.coeff w.length (p * q) else 0) =
      ∑ k ∈ range (w.length + 1),
        (if w.take k = List.replicate (w.take k).length γ then
            PowerSeries.coeff (w.take k).length p else 0) *
        (if w.drop k = List.replicate (w.drop k).length γ then
            PowerSeries.coeff (w.drop k).length q else 0)
    by_cases hw : w = List.replicate w.length γ
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim), PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have htake : w.take k = List.replicate (w.take k).length γ := by
        conv_lhs => rw [hw]
        rw [List.take_replicate, List.length_take_of_le hk_le, Nat.min_eq_left hk_le]
      have hdrop : w.drop k = List.replicate (w.drop k).length γ := by
        conv_lhs => rw [hw]
        rw [List.drop_replicate, List.length_drop]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h htake).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hdrop).elim),
        List.length_take_of_le hk_le, List.length_drop]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim)]
      symm
      refine sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ w.length := Nat.lt_succ_iff.mp (mem_range.mp hk)
      by_cases h1 : w.take k = List.replicate (w.take k).length γ
      · by_cases h2 : w.drop k = List.replicate (w.drop k).length γ
        · exfalso; apply hw
          have hcat := List.take_append_drop k w
          rw [h1, h2, ← List.replicate_add, List.length_take_of_le hk_le, List.length_drop,
            Nat.add_sub_of_le hk_le] at hcat
          exact hcat.symm
        · rw [ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), mul_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim), zero_mul]
  map_zero' := by
    ext w
    change (if w = List.replicate w.length γ then PowerSeries.coeff w.length (0 : PowerSeries ℝ)
      else 0) = 0
    simp
  map_add' p q := by
    ext w
    change (if w = List.replicate w.length γ then PowerSeries.coeff w.length (p + q) else 0) =
      (if w = List.replicate w.length γ then PowerSeries.coeff w.length p else 0) +
      (if w = List.replicate w.length γ then PowerSeries.coeff w.length q else 0)
    by_cases hw : w = List.replicate w.length γ
    · simp only [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim), map_add]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim), add_zero]
  commutes' r := by
    ext w
    cases w with
    | nil =>
      change (if ([] : List ι) = List.replicate 0 γ then
        PowerSeries.coeff 0 (PowerSeries.C r) else 0) = (C r).coeff []
      simp
    | cons a tl =>
      change (if a :: tl = List.replicate (a :: tl).length γ then
        PowerSeries.coeff (a :: tl).length (PowerSeries.C r) else 0) = (C r).coeff (a :: tl)
      simp

theorem coeff_embedGen [DecidableEq ι] (γ : ι) (p : PowerSeries ℝ) (w : List ι) :
    (embedGen γ p).coeff w =
      if w = List.replicate w.length γ then PowerSeries.coeff w.length p else 0 := by
  rfl

theorem embedGen_X [DecidableEq ι] (γ : ι) :
    embedGen γ PowerSeries.X = gen γ := by
  ext w
  rw [coeff_embedGen, coeff_gen]
  cases w with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil =>
      by_cases ha : a = γ <;> simp [ha]
    | cons b tl' =>
      simp [PowerSeries.coeff_X]

/-- Formal exponential `exp(f) = ∑_{k ≥ 0} (1 / k!) f^k` in `𝔸` (`main.tex:400`).
For `f ∈ 𝔸_{≥ 1}`, `(f^k).coeff w = 0` whenever `k > w.length`, so the sum up to `w.length`
is exact. -/
noncomputable def formalExp (f : FormalNoncommSeries ℝ ι) : FormalNoncommSeries ℝ ι :=
  ⟨fun w ↦ ∑ k ∈ range (w.length + 1), (1 / (k.factorial : ℝ)) * (f ^ k).coeff w⟩

theorem coeff_formalExp (f : FormalNoncommSeries ℝ ι) (w : List ι) :
    (formalExp f).coeff w =
      ∑ k ∈ range (w.length + 1), (1 / (k.factorial : ℝ)) * (f ^ k).coeff w := by
  rfl

theorem coeff_formalExp_nil (f : FormalNoncommSeries ℝ ι) :
    (formalExp f).coeff [] = 1 := by
  simp [coeff_formalExp]

theorem formalExp_inDegreeGe_sub_one {f : FormalNoncommSeries ℝ ι} :
    InDegreeGe 1 (formalExp f - 1) := by
  intro w hw
  have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hnil
  simp [coeff_formalExp]

theorem formalExp_gen_eq_embedGen [DecidableEq ι] (γ : ι) (c : ℝ) :
    formalExp (c • gen γ) = embedGen γ (PowerSeries.rescale c (PowerSeries.exp ℝ)) := by
  ext w
  rw [coeff_formalExp, coeff_embedGen]
  have hpow : ∀ k, (c • gen γ) ^ k = embedGen γ ((PowerSeries.C c * PowerSeries.X) ^ k) := by
    intro k
    rw [map_pow, map_mul, embedGen_X]
    have hC : embedGen γ (PowerSeries.C c) = C c := by
      ext u; cases u <;> simp [coeff_embedGen, PowerSeries.coeff_C]
    rw [hC, C_mul_eq_smul]
  simp_rw [hpow, coeff_embedGen]
  by_cases hw : w = List.replicate w.length γ
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim)]
    have hterm : ∀ k ∈ range (w.length + 1),
        (1 / (k.factorial : ℝ)) *
          (if w = List.replicate w.length γ then
            PowerSeries.coeff w.length ((PowerSeries.C c * PowerSeries.X) ^ k) else 0) =
        if k = w.length then c ^ w.length / (w.length.factorial : ℝ) else 0 := by
      intro k _
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hw).elim), mul_pow, ← map_pow, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      by_cases hkw : k = w.length
      · subst hkw; simp; ring
      · simp [hkw, Ne.symm hkw]
    rw [sum_congr rfl hterm, sum_ite_eq' (range (w.length + 1)) w.length]
    rw [ite_eq_left_iff.mpr (fun h ↦ (h (mem_range.mpr (Nat.lt_succ_self _))).elim)]
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp, eq_ratCast]
    push_cast
    ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim)]
    refine sum_eq_zero fun k _ ↦ ?_
    rw [ite_eq_right_iff.mpr (fun h ↦ (hw h).elim), mul_zero]

theorem formalExp_gen_pow [DecidableEq ι] (γ : ι) (c : ℕ) :
    (formalExp (gen γ)) ^ c = formalExp ((c : ℝ) • gen γ) := by
  have h1 : formalExp (gen γ) = embedGen γ (PowerSeries.exp ℝ) := by
    simpa using formalExp_gen_eq_embedGen γ 1
  rw [h1, ← map_pow, PowerSeries.exp_pow_eq_rescale_exp, formalExp_gen_eq_embedGen]

theorem coeff_formalExp_weightedGen [Fintype ι] [DecidableEq ι] (M : ℕ) (μ : ι → ℝ)
    (w : List ι) :
    (formalExp ((M : ℝ) • weightedGen μ)).coeff w =
      ((M : ℝ) ^ w.length / (w.length.factorial : ℝ)) * (w.map μ).prod := by
  rw [coeff_formalExp]
  have hsmul : ∀ k, ((M : ℝ) • weightedGen μ) ^ k = (M : ℝ) ^ k • (weightedGen μ) ^ k := by
    intro k; rw [smul_pow]
  simp_rw [hsmul, coeff_smul, coeff_weightedGen_pow]
  rw [sum_eq_single w.length]
  · simp; ring
  · intro k _ hk; simp [Ne.symm hk]
  · intro h; exact (h (mem_range.mpr (Nat.lt_succ_self _))).elim

/-- Word evolution operator `E_α := e^{ℒ_{α_M}} ⋯ e^{ℒ_{α_1}}` (`main.tex:395`, Eq. `eq:E_alpha`,
where `α 0` sits rightmost). -/
noncomputable def wordExp [DecidableEq ι] {M : ℕ} (α : Fin M → ι) :
    FormalNoncommSeries ℝ ι :=
  ((wordOfFn α).reverse.map fun γ ↦ formalExp (gen γ)).prod

/-- Expansion of `wordExp α` as the reversed product of single-generator formal exponentials. -/
theorem wordExp_eq_map_prod [DecidableEq ι] {M : ℕ} (α : Fin M → ι) :
    wordExp α = ((wordOfFn α).reverse.map fun γ ↦ formalExp (gen γ)).prod := by
  rfl

/-- Product form of `E_α` over its run decomposition:
`E_α = e^{c_L ℒ_{g_L}} ⋯ e^{c_1 ℒ_{g_1}}` (`main.tex:513-515`). -/
theorem wordExp_eq_runs_prod [DecidableEq ι] {M : ℕ} (α : Fin M → ι) :
    wordExp α =
      ((runDecompFn α).reverse.map fun p ↦ formalExp ((p.2 : ℝ) • gen p.1)).prod := by
  unfold wordExp
  rw [← expandRuns_runDecompFn α]
  generalize runDecompFn α = r
  induction r with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨g, c⟩
    simp only [expandRuns_cons, List.reverse_append, List.reverse_replicate, List.map_append,
      List.prod_append, List.reverse_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.map_replicate, List.prod_replicate, ih, formalExp_gen_pow]

/-- Constant term (empty-word coefficient) of `wordExp α` is `1`. -/
theorem coeff_wordExp_nil [DecidableEq ι] {M : ℕ} (α : Fin M → ι) :
    (wordExp α).coeff [] = 1 := by
  unfold wordExp
  generalize (wordOfFn α).reverse = l
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp [coeff_mul, coeff_formalExp_nil, ih]

/-- The order-`M` sampling condition (`main.tex:404-406`, Eq. `eq:kth_order_constraint`):
`∑_{α ∈ Ω^M} q(α) E_α ≡ e^{M ℒ} (mod 𝔸_{≥ M + 1})`. -/
def IsOrderMScheme [Fintype ι] [DecidableEq ι] (M : ℕ) (μ : ι → ℝ)
    (q : (Fin M → ι) → ℝ) : Prop :=
  ModEqDeg M (∑ α : Fin M → ι, q α • wordExp α) (formalExp ((M : ℝ) • weightedGen μ))

/-- Characterization of `IsOrderMScheme M μ q` as a degree-`M` congruence. -/
theorem isOrderMScheme_iff [Fintype ι] [DecidableEq ι] {M : ℕ} {μ : ι → ℝ}
    {q : (Fin M → ι) → ℝ} :
    IsOrderMScheme M μ q ↔
      ModEqDeg M (∑ α : Fin M → ι, q α • wordExp α) (formalExp ((M : ℝ) • weightedGen μ)) := by
  rfl

/-! ### Reusable Power-Series Exponential and Word-Expansion Lemmas -/

/-- Formal exponential of a power series `U : PowerSeries A` with zero constant term,
defined coefficientwise by finite sums. -/
noncomputable def expPS {A : Type*} [Ring A] [Algebra ℝ A] (U : PowerSeries A) :
    PowerSeries A :=
  PowerSeries.mk fun k ↦
    ∑ n ∈ range (k + 1), (1 / (n.factorial : ℝ)) • PowerSeries.coeff k (U ^ n)

theorem coeff_expPS {A : Type*} [Ring A] [Algebra ℝ A] (U : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (expPS U) =
      ∑ n ∈ range (k + 1), (1 / (n.factorial : ℝ)) • PowerSeries.coeff k (U ^ n) := by
  exact PowerSeries.coeff_mk k _

theorem coeff_pow_eq_zero_of_lt {A : Type*} [Ring A] {U : PowerSeries A}
    (hU : PowerSeries.coeff 0 U = 0) :
    ∀ n k, k < n → PowerSeries.coeff k (U ^ n) = 0 := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    by_cases hjk : j = k
    · subst hjk
      rw [Nat.sub_self, hU, mul_zero]
    · rw [ih j (by omega), zero_mul]

theorem coeff_expPS_eq_sum_of_le {A : Type*} [Ring A] [Algebra ℝ A] {U : PowerSeries A}
    (hU : PowerSeries.coeff 0 U = 0) {k N : ℕ} (hkN : k ≤ N) :
    PowerSeries.coeff k (expPS U) =
      ∑ n ∈ range (N + 1), (1 / (n.factorial : ℝ)) • PowerSeries.coeff k (U ^ n) := by
  rw [coeff_expPS]
  refine sum_subset (fun x hx ↦ mem_range.mpr (by rw [mem_range] at hx; omega)) fun n _ hn ↦ ?_
  have hlt : k < n := by simp only [mem_range, not_lt] at hn; omega
  rw [coeff_pow_eq_zero_of_lt hU n k hlt, smul_zero]

/-- Scalar `ℝ`-linearity of `PowerSeries.coeff` on `PowerSeries A` for any `ℝ`-algebra `A`. -/
private lemma coeff_smul_real {A : Type*} [Ring A] [Algebra ℝ A] (r : ℝ) (P : PowerSeries A)
    (k : ℕ) : PowerSeries.coeff k (r • P) = r • PowerSeries.coeff k P := by
  rfl

/-- Multiplicativity `expPS (U + V) = expPS U * expPS V` for commuting zero-constant-term
power series `U, V : PowerSeries A`. -/
theorem expPS_add_of_commute {A : Type*} [Ring A] [Algebra ℝ A] {U V : PowerSeries A}
    (hU : PowerSeries.coeff 0 U = 0) (hV : PowerSeries.coeff 0 V = 0) (hcomm : Commute U V) :
    expPS (U + V) = expPS U * expPS V := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_expPS]
  have hexpL :
      ∑ n ∈ range (k + 1), (1 / (n.factorial : ℝ)) • PowerSeries.coeff k ((U + V) ^ n) =
      ∑ n ∈ range (k + 1), ∑ a ∈ range (n + 1),
        (1 / ((a.factorial : ℝ) * ((n - a).factorial : ℝ))) •
          PowerSeries.coeff k (U ^ a * V ^ (n - a)) := by
    refine sum_congr rfl fun n _ ↦ ?_
    rw [hcomm.add_pow n, map_sum, smul_sum]
    refine sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hnat : ((U ^ a * V ^ (n - a)) * (Nat.choose n a : PowerSeries A)) =
        (Nat.choose n a : ℝ) • (U ^ a * V ^ (n - a)) := by
      rw [← Nat.cast_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hnat, coeff_smul_real, smul_smul]
    congr 1
    have hch : (Nat.choose n a : ℝ) * (a.factorial : ℝ) * ((n - a).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha_le
    have hch0 : (Nat.choose n a : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos ha_le).ne'
    have haf : (a.factorial : ℝ) ≠ 0 := by positivity
    have hbf : ((n - a).factorial : ℝ) ≠ 0 := by positivity
    have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
    rw [← hch]
    field_simp
  rw [hexpL]
  have hprod_expand : ∀ a b,
      PowerSeries.coeff k (U ^ a * V ^ b) =
        ∑ j ∈ range (k + 1), PowerSeries.coeff j (U ^ a) * PowerSeries.coeff (k - j) (V ^ b) := by
    intro a b
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [hprod_expand, smul_sum]
  have hR :
      (∑ j ∈ range (k + 1),
        (∑ a ∈ range (j + 1), (1 / (a.factorial : ℝ)) • PowerSeries.coeff j (U ^ a)) *
        (∑ b ∈ range (k - j + 1), (1 / (b.factorial : ℝ)) • PowerSeries.coeff (k - j) (V ^ b))) =
      ∑ j ∈ range (k + 1), ∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
        (1 / ((a.factorial : ℝ) * (b.factorial : ℝ))) •
          (PowerSeries.coeff j (U ^ a) * PowerSeries.coeff (k - j) (V ^ b)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub1 :
        ∑ a ∈ range (j + 1), (1 / (a.factorial : ℝ)) • PowerSeries.coeff j (U ^ a) =
        ∑ a ∈ range (k + 1), (1 / (a.factorial : ℝ)) • PowerSeries.coeff j (U ^ a) :=
      sum_subset (fun x hx ↦ mem_range.mpr (by rw [mem_range] at hx; omega)) fun a _ ha ↦ by
        rw [coeff_pow_eq_zero_of_lt hU a j (by simp only [mem_range, not_lt] at ha; omega),
          smul_zero]
    have hsub2 :
        ∑ b ∈ range (k - j + 1), (1 / (b.factorial : ℝ)) • PowerSeries.coeff (k - j) (V ^ b) =
        ∑ b ∈ range (k + 1), (1 / (b.factorial : ℝ)) • PowerSeries.coeff (k - j) (V ^ b) :=
      sum_subset (fun x hx ↦ mem_range.mpr (by rw [mem_range] at hx; omega)) fun b _ hb ↦ by
        rw [coeff_pow_eq_zero_of_lt hV b (k - j) (by simp only [mem_range, not_lt] at hb; omega),
          smul_zero]
    rw [hsub1, hsub2, sum_mul]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_smul_comm]
    congr 1
    ring
  rw [hR]
  -- Move `j` to the outside on LHS: `(n, a, j) ↦ (n, j, a) ↦ (j, n, a)`
  conv_lhs =>
    arg 2; ext n; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  let T : Finset (ℕ × ℕ) := (range (k + 1)) ×ˢ (range (k + 1))
  let Tle : Finset (ℕ × ℕ) := T.filter fun p ↦ p.1 + p.2 ≤ k
  have hT :
      (∑ a ∈ range (k + 1), ∑ b ∈ range (k + 1),
        (1 / ((a.factorial : ℝ) * (b.factorial : ℝ))) •
          (PowerSeries.coeff j (U ^ a) * PowerSeries.coeff (k - j) (V ^ b))) =
      ∑ p ∈ Tle,
        (1 / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) •
          (PowerSeries.coeff j (U ^ p.1) * PowerSeries.coeff (k - j) (V ^ p.2)) := by
    rw [← sum_product']
    symm
    refine sum_subset (filter_subset _ _) fun p hp hnot ↦ ?_
    have hgt : k < p.1 + p.2 := by
      simp only [Tle, mem_filter] at hnot
      exact not_le.mp fun h ↦ hnot ⟨hp, h⟩
    by_cases haj : j < p.1
    · rw [coeff_pow_eq_zero_of_lt hU p.1 j haj, zero_mul, smul_zero]
    · rw [coeff_pow_eq_zero_of_lt hV p.2 (k - j) (by omega), mul_zero, smul_zero]
  rw [hT, sum_sigma']
  refine sum_bij (fun p _ ↦ (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨n, a⟩ hp
    simp only [mem_sigma, mem_range] at hp
    simp only [Tle, T, mem_filter, mem_product, mem_range]
    omega
  · rintro ⟨n₁, a₁⟩ h1 ⟨n₂, a₂⟩ h2 heq
    simp only [mem_sigma, mem_range] at h1 h2
    simp only [Prod.mk.injEq] at heq
    exact Sigma.ext (by dsimp; omega) (heq_of_eq (by dsimp; omega))
  · rintro ⟨a, b⟩ hp
    simp only [Tle, T, mem_filter, mem_product, mem_range] at hp
    refine ⟨⟨a + b, a⟩, ?_, ?_⟩
    · simp only [mem_sigma, mem_range]; omega
    · simp
  · rintro ⟨n, a⟩ _
    rfl

/-- Reversed word expansion of `(∑_γ X_γ)^n` (`main.tex:494-496`). -/
theorem sum_pow_eq_sum_word_prod {A : Type*} [Ring A] [Fintype ι] (X : ι → A) (n : ℕ) :
    (∑ γ : ι, X γ) ^ n = ∑ δ : Fin n → ι, ((wordOfFn δ).reverse.map X).prod := by
  induction n with
  | zero =>
    simp [wordOfFn_zero]
  | succ n ih =>
    rw [pow_succ', ih, sum_mul]
    simp_rw [mul_sum]
    rw [← Finset.sum_product']
    refine sum_bij (fun p _ ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · rintro ⟨g₁, δ₁⟩ _ ⟨g₂, δ₂⟩ _ heq
      have hg : g₁ = g₂ := by
        have h := congrFun heq (Fin.last n)
        simpa using h
      have hδ : δ₁ = δ₂ := by
        ext i
        have h := congrFun heq i.castSucc
        simpa using h
      exact Prod.ext hg hδ
    · intro δ _
      refine ⟨(δ (Fin.last n), Fin.init δ), mem_univ _, ?_⟩
      exact Fin.snoc_init_self δ
    · rintro ⟨g, δ⟩ _
      rw [wordOfFn_snoc, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, List.prod_cons]

/-- Grouping a reversed word product by its run decomposition (`main.tex:497`). -/
theorem word_prod_eq_runs_prod {A : Type*} [Ring A] [DecidableEq ι] (X : ι → A)
    {n : ℕ} (δ : Fin n → ι) :
    ((wordOfFn δ).reverse.map X).prod =
      ((runDecompFn δ).reverse.map fun p ↦ (X p.1) ^ p.2).prod := by
  rw [← expandRuns_runDecompFn δ]
  generalize runDecompFn δ = r
  induction r with
  | nil => simp
  | cons p tl ih =>
    rcases p with ⟨g, c⟩
    simp only [expandRuns_cons, List.reverse_append, List.reverse_replicate, List.map_append,
      List.prod_append, List.reverse_cons, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, List.map_replicate, List.prod_replicate, ih]

/-- Coefficient of a product of `L` power series as a sum over `Fin L → ℕ` summing to `M`. -/
theorem coeff_list_prod_powerSeries {A : Type*} [Ring A] :
    ∀ (L : List (PowerSeries A)) (M : ℕ),
      PowerSeries.coeff M L.prod =
        ∑ c ∈ (Fintype.piFinset fun _ : Fin L.length ↦ range (M + 1)).filter
            (fun c ↦ ∑ l : Fin L.length, c l = M),
          (List.ofFn fun l : Fin L.length ↦ PowerSeries.coeff (c l) (L.get l)).prod := by
  intro L
  induction L with
  | nil =>
    intro M
    simp only [List.prod_nil, PowerSeries.coeff_one, List.length_nil, List.ofFn_zero]
    by_cases hM : M = 0
    · subst hM
      simp
    · simp only [hM, ↓reduceIte]
      symm
      refine sum_eq_zero fun c hc ↦ ?_
      simp only [mem_filter] at hc
      exact (hM hc.2.symm).elim
  | cons P tl ih =>
    intro M
    rw [List.prod_cons, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp_rw [ih]
    simp_rw [mul_sum]
    rw [sum_sigma']
    refine sum_bij (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨a, c⟩ hp
      simp only [mem_sigma, mem_filter, Fintype.mem_piFinset, mem_range] at hp ⊢
      refine ⟨fun i ↦ ?_, ?_⟩
      · refine Fin.cases ?_ ?_ i
        · exact hp.1
        · intro j
          simp only [Fin.cons_succ]
          have := hp.2.1 j
          omega
      · change ∑ l : Fin (tl.length + 1), Fin.cons a c l = M
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [hp.2.2]
        omega
    · rintro ⟨a₁, c₁⟩ _ ⟨a₂, c₂⟩ _ heq
      have ha : a₁ = a₂ := by simpa using congrFun heq 0
      have hc : c₁ = c₂ := by
        ext j
        simpa using congrFun heq j.succ
      subst ha; subst hc; rfl
    · intro c hc
      simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hc
      have hsum : c 0 + ∑ j : Fin tl.length, c j.succ = M := by
        simpa [Fin.sum_univ_succ] using hc.2
      refine ⟨⟨c 0, fun j ↦ c j.succ⟩, ?_, ?_⟩
      · simp only [mem_sigma, mem_filter, Fintype.mem_piFinset, mem_range]
        refine ⟨by omega, fun j ↦ ?_, by omega⟩
        have hle : c j.succ ≤ ∑ i : Fin tl.length, c i.succ :=
          single_le_sum (f := fun i : Fin tl.length ↦ c i.succ) (fun _ _ ↦ Nat.zero_le _)
            (mem_univ j)
        omega
      · ext i
        refine Fin.cases rfl (fun _ ↦ rfl) i
    · rintro ⟨a, c⟩ _
      rw [List.ofFn_succ, List.prod_cons]
      simp

end FormalNoncommSeries

end Papers.arxiv_2608_29756

end
