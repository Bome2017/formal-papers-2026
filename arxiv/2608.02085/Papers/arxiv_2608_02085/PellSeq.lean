module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Jinlong Tang, Guoce Xin, Chen
   Zhang, "Counterexamples to the Minimum Period Conjecture for Restricted Partition Functions",
   arXiv:2608.02085, https://arxiv.org/abs/2608.02085. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Negative Pell Solutions and Infinite Counterexample Parameter Sequences

This module formalizes the Pell reduction and Diophantine parameter construction from Section 5
of Feihu Liu, Jinlong Tang, Guoce Xin, and Chen Zhang, *Counterexamples to the Minimum Period
Conjecture for Restricted Partition Functions*
(`PeriodCollapseBeck5.tex`, `arXiv:2608.02085`):

1. **Pell reduction** (`lem:pell-reduction`): the polynomial identity relating
   $(8 + u + M)^2 - (16 + 3 u + 3 M^2)$ to $(2 u + 2 M + 13)^2 - 3 (2 M - 1)^2 + 26$, yielding
   the equivalence between $(8 + u + M)^2 = 16 + 3 u + 3 M^2$ and the negative Pell equation
   $Y^2 - 3 X^2 = -26$.
2. **Negative Pell sequence in $\mathbb{Z}[\sqrt{3}]$** (`prop:pell-sequence`): the sequence
   $Y_r + X_r \sqrt{3} = (43 + 25 \sqrt{3}) (97 + 56 \sqrt{3})^r$ in `ℤ√3`, its equivalent linear
   recurrence (both over `ℤ` and as a natural-number pair recurrence `pellNatPair`), positivity,
   exact norm $Y_r^2 - 3 X_r^2 = -26$, congruences modulo $4$, the gap bound $Y_r - X_r > 14$, and
   strict monotonicity of $(X_r)$.
3. **Derived natural-number parameters** (`thm:infinitely-many-cancellations`): the sequences
   $M_r = (X_r + 1) / 2$ and $u_r = (Y_r - X_r - 14) / 2$ on `ℕ`, proving oddness and lower
   bounds for $M_r$, positivity of $u_r$, the cancellation equation
   $(8 + u_r + M_r)^2 = 16 + 3 u_r + 3 M_r^2$, strict monotonicity of $(M_r)$, and injectivity of
   $r \mapsto (u_r, M_r)$.

## Main declarations

- `Papers.arxiv_2608_02085.pellReduction_identity`,
  `Papers.arxiv_2608_02085.sq_cancellation_iff_negative_pell`: algebraic reduction of
  $(8 + u + M)^2 = 16 + 3 u + 3 M^2$ to $Y^2 - 3 X^2 = -26$.
- `Papers.arxiv_2608_02085.pellZsqrtd`, `pellY`, `pellX`, `pellNatPair`,
  `pellNatPair_fst_eq_pellY`, `pellNatPair_snd_eq_pellX`: power-product sequence in `ℤ√3`, integer
  coordinates $(Y_r, X_r)$, and natural-number pair recurrence.
- `Papers.arxiv_2608_02085.pellY_pos`, `pellX_pos`, `pellY_sq_sub_three_mul_pellX_sq`,
  `pellY_mod_four`, `pellX_mod_four`, `pellY_sub_pellX_gt_fourteen`, `pellX_strictMono`,
  `pellX_ge_25`: structural properties (i)--(v) of $(Y_r, X_r)$.
- `Papers.arxiv_2608_02085.counterexampleM`, `counterexampleU`, `counterexampleM_zero`,
  `counterexampleU_zero`, `odd_counterexampleM`, `thirteen_le_counterexampleM`,
  `three_le_counterexampleM`, `counterexampleU_pos`, `counterexample_sq_eq`,
  `counterexampleM_strictMono`, `counterexamplePair_injective`: derived natural-number parameter
  sequences $(u_r, M_r)$ and their cancellation, parity, bound, and injectivity properties.

## Source correspondence

Corresponds to `PeriodCollapseBeck5.tex`:
- , : `pellReduction_identity`,
  `sq_cancellation_iff_negative_pell`.
- , , :
  `pellZsqrtd`, `pellY`, `pellX`, `pellNatPair`, `pellNatPair_fst_eq_pellY`,
  `pellNatPair_snd_eq_pellX`, `pellY_zero`, `pellX_zero`, `pellY_succ`, `pellX_succ`, `pellY_pos`,
  `pellX_pos`, `pellY_sq_sub_three_mul_pellX_sq`, `pellY_mod_four`, `pellX_mod_four`,
  `pellY_sub_pellX_gt_fourteen`, `pellX_strictMono`, `pellX_ge_25`.
- ,  (ingredients for
  ): `counterexampleM`, `counterexampleU`,
  `counterexampleM_zero`, `counterexampleU_zero`, `odd_counterexampleM`,
  `thirteen_le_counterexampleM`, `three_le_counterexampleM`, `counterexampleU_pos`,
  `counterexample_sq_eq`, `counterexampleM_strictMono`, `counterexamplePair_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_02085

/-- Algebraic identity relating $(8 + u + M)^2 - (16 + 3 u + 3 M^2)$ to the negative Pell form
$Y^2 - 3 X^2 + 26$ under $Y = 2 u + 2 M + 13$ and $X = 2 M - 1$. -/
theorem pellReduction_identity (u M : ℤ) :
    (2 * u + 2 * M + 13) ^ 2 - 3 * (2 * M - 1) ^ 2 + 26 =
      4 * ((8 + u + M) ^ 2 - (16 + 3 * u + 3 * M ^ 2)) := by
  ring

/-- Equivalence between $(8 + u + M)^2 = 16 + 3 u + 3 M^2$ and the negative Pell equation
$(2 u + 2 M + 13)^2 - 3 (2 M - 1)^2 = -26$ for integers $u$ and $M$. -/
theorem sq_cancellation_iff_negative_pell (u M : ℤ) :
    (8 + u + M) ^ 2 = 16 + 3 * u + 3 * M ^ 2 ↔
      (2 * u + 2 * M + 13) ^ 2 - 3 * (2 * M - 1) ^ 2 = -26 := by
  have hid := pellReduction_identity u M
  omega

/-- The $r$-th element $Y_r + X_r \sqrt{3} = (43 + 25 \sqrt{3})(97 + 56 \sqrt{3})^r$ in
$\mathbb{Z}[\sqrt{3}]$. -/
def pellZsqrtd (r : ℕ) : ℤ√3 := ⟨43, 25⟩ * ⟨97, 56⟩ ^ r

/-- The integer sequence $Y_r = \mathrm{re}((43 + 25 \sqrt{3})(97 + 56 \sqrt{3})^r)$. -/
def pellY (r : ℕ) : ℤ := (pellZsqrtd r).re

/-- The integer sequence $X_r = \mathrm{im}((43 + 25 \sqrt{3})(97 + 56 \sqrt{3})^r)$. -/
def pellX (r : ℕ) : ℤ := (pellZsqrtd r).im

/-- Definitional formula for `pellZsqrtd`. -/
lemma pellZsqrtd_def (r : ℕ) : pellZsqrtd r = ⟨43, 25⟩ * ⟨97, 56⟩ ^ r := rfl

/-- Definitional formula for `pellY`. -/
lemma pellY_def (r : ℕ) : pellY r = (pellZsqrtd r).re := rfl

/-- Definitional formula for `pellX`. -/
lemma pellX_def (r : ℕ) : pellX r = (pellZsqrtd r).im := rfl

/-- Explicit natural-number recurrence $(Y_r, X_r)$ starting at $(43, 25)$ and multiplying by
$\begin{pmatrix} 97 & 168 \\ 56 & 97 \end{pmatrix}$ at each step. -/
def pellNatPair : ℕ → ℕ × ℕ
  | 0 => (43, 25)
  | r + 1 =>
    let p := pellNatPair r
    (97 * p.1 + 168 * p.2, 56 * p.1 + 97 * p.2)

/-- Initial value $Y_0 = 43$. -/
@[simp, grind =]
lemma pellY_zero : pellY 0 = 43 := by
  simp [pellY_def, pellZsqrtd_def]

/-- Initial value $X_0 = 25$. -/
@[simp, grind =]
lemma pellX_zero : pellX 0 = 25 := by
  simp [pellX_def, pellZsqrtd_def]

/-- Step recurrence $Y_{r + 1} = 97 Y_r + 168 X_r$. -/
@[simp, grind =]
lemma pellY_succ (r : ℕ) : pellY (r + 1) = 97 * pellY r + 168 * pellX r := by
  rw [pellY_def, pellX_def, pellZsqrtd_def, pow_succ, ← mul_assoc, ← pellZsqrtd_def, Zsqrtd.re_mul]
  change (pellZsqrtd r).re * 97 + 3 * (pellZsqrtd r).im * 56 =
    97 * (pellZsqrtd r).re + 168 * (pellZsqrtd r).im
  ring

/-- Step recurrence $X_{r + 1} = 56 Y_r + 97 X_r$. -/
@[simp, grind =]
lemma pellX_succ (r : ℕ) : pellX (r + 1) = 56 * pellY r + 97 * pellX r := by
  rw [pellX_def, pellY_def, pellZsqrtd_def, pow_succ, ← mul_assoc, ← pellZsqrtd_def, Zsqrtd.im_mul]
  change (pellZsqrtd r).re * 56 + (pellZsqrtd r).im * 97 =
    56 * (pellZsqrtd r).re + 97 * (pellZsqrtd r).im
  ring

/-- Initial value `(pellNatPair 0) = (43, 25)`. -/
@[simp, grind =]
lemma pellNatPair_zero : pellNatPair 0 = (43, 25) := rfl

/-- Step recurrence for `pellNatPair`. -/
@[simp, grind =]
lemma pellNatPair_succ (r : ℕ) :
    pellNatPair (r + 1) =
      (97 * (pellNatPair r).1 + 168 * (pellNatPair r).2,
       56 * (pellNatPair r).1 + 97 * (pellNatPair r).2) := rfl

private lemma pellNatPair_eq_pellY_and_pellX :
    ∀ r : ℕ, ((pellNatPair r).1 : ℤ) = pellY r ∧ ((pellNatPair r).2 : ℤ) = pellX r
  | 0 => by simp
  | r + 1 => by
    obtain ⟨hY, hX⟩ := pellNatPair_eq_pellY_and_pellX r
    simp only [pellNatPair_succ, pellY_succ, pellX_succ]
    push_cast
    rw [hY, hX]
    exact ⟨rfl, rfl⟩

/-- The first component of `pellNatPair r` coerces to `pellY r`. -/
lemma pellNatPair_fst_eq_pellY (r : ℕ) : ((pellNatPair r).1 : ℤ) = pellY r :=
  (pellNatPair_eq_pellY_and_pellX r).1

/-- The second component of `pellNatPair r` coerces to `pellX r`. -/
lemma pellNatPair_snd_eq_pellX (r : ℕ) : ((pellNatPair r).2 : ℤ) = pellX r :=
  (pellNatPair_eq_pellY_and_pellX r).2

private lemma pellY_pos_and_pellX_pos : ∀ r : ℕ, 0 < pellY r ∧ 0 < pellX r
  | 0 => by simp
  | r + 1 => by
    obtain ⟨hY, hX⟩ := pellY_pos_and_pellX_pos r
    simp only [pellY_succ, pellX_succ]
    exact ⟨by omega, by omega⟩

/-- Positivity of $Y_r$ for all $r \in \mathbb{N}$. -/
theorem pellY_pos (r : ℕ) : 0 < pellY r := (pellY_pos_and_pellX_pos r).1

/-- Positivity of $X_r$ for all $r \in \mathbb{N}$. -/
theorem pellX_pos (r : ℕ) : 0 < pellX r := (pellY_pos_and_pellX_pos r).2

/-- Negative Pell identity $Y_r^2 - 3 X_r^2 = -26$ for all $r \in \mathbb{N}$. -/
theorem pellY_sq_sub_three_mul_pellX_sq (r : ℕ) : pellY r ^ 2 - 3 * pellX r ^ 2 = -26 := by
  have hunit : (⟨97, 56⟩ : ℤ√3).norm = 1 := by simp [Zsqrtd.norm_def]
  have hbase : (⟨43, 25⟩ : ℤ√3).norm = -26 := by simp [Zsqrtd.norm_def]
  have hnorm : (pellZsqrtd r).norm = -26 := by
    rw [pellZsqrtd_def, Zsqrtd.norm_mul, hbase]
    have hpow : (⟨97, 56⟩ ^ r : ℤ√3).norm = 1 := by
      simpa [Zsqrtd.normMonoidHom, hunit] using
        map_pow (Zsqrtd.normMonoidHom (d := 3)) ⟨97, 56⟩ r
    rw [hpow, mul_one]
  have hdef : (pellZsqrtd r).norm = pellY r ^ 2 - 3 * pellX r ^ 2 := by
    rw [Zsqrtd.norm_def, pellY_def, pellX_def]
    ring
  rw [← hdef, hnorm]

private lemma pellY_and_pellX_mod_four : ∀ r : ℕ, pellY r % 4 = 3 ∧ pellX r % 4 = 1
  | 0 => by simp
  | r + 1 => by
    obtain ⟨hY, hX⟩ := pellY_and_pellX_mod_four r
    simp only [pellY_succ, pellX_succ]
    omega

/-- Congruence $Y_r \equiv 3 \pmod{4}$ for all $r \in \mathbb{N}$. -/
theorem pellY_mod_four (r : ℕ) : pellY r % 4 = 3 := (pellY_and_pellX_mod_four r).1

/-- Congruence $X_r \equiv 1 \pmod{4}$ for all $r \in \mathbb{N}$. -/
theorem pellX_mod_four (r : ℕ) : pellX r % 4 = 1 := (pellY_and_pellX_mod_four r).2

/-- Lower bound $Y_r - X_r > 14$ for all $r \in \mathbb{N}$. -/
theorem pellY_sub_pellX_gt_fourteen : ∀ r : ℕ, 14 < pellY r - pellX r
  | 0 => by simp
  | r + 1 => by
    have hY := pellY_pos r
    have hX := pellX_pos r
    simp only [pellY_succ, pellX_succ]
    omega

/-- The sequence $(X_r)_{r \in \mathbb{N}}$ is strictly increasing. -/
theorem pellX_strictMono : StrictMono pellX :=
  strictMono_nat_of_lt_succ fun r ↦ by
    have hY := pellY_pos r
    have hX := pellX_pos r
    rw [pellX_succ]
    omega

/-- Lower bound $25 \le X_r$ for all $r \in \mathbb{N}$. -/
theorem pellX_ge_25 (r : ℕ) : 25 ≤ pellX r := by
  simpa using pellX_strictMono.monotone (Nat.zero_le r)

/-- Derived parameter $M_r = (X_r + 1) / 2$ on $\mathbb{N}$. -/
def counterexampleM (r : ℕ) : ℕ := ((pellNatPair r).2 + 1) / 2

/-- Derived parameter $u_r = (Y_r - X_r - 14) / 2$ on $\mathbb{N}$. -/
def counterexampleU (r : ℕ) : ℕ := ((pellNatPair r).1 - (pellNatPair r).2 - 14) / 2

/-- Definitional formula for `counterexampleM`. -/
lemma counterexampleM_def (r : ℕ) : counterexampleM r = ((pellNatPair r).2 + 1) / 2 := rfl

/-- Definitional formula for `counterexampleU`. -/
lemma counterexampleU_def (r : ℕ) :
    counterexampleU r = ((pellNatPair r).1 - (pellNatPair r).2 - 14) / 2 := rfl

/-- Initial value $M_0 = 13$. -/
@[simp, grind =]
lemma counterexampleM_zero : counterexampleM 0 = 13 := rfl

/-- Initial value $u_0 = 2$. -/
@[simp, grind =]
lemma counterexampleU_zero : counterexampleU 0 = 2 := rfl

/-- For every $r \in \mathbb{N}$, `counterexampleM r` is odd. -/
theorem odd_counterexampleM (r : ℕ) : Odd (counterexampleM r) := by
  rw [counterexampleM_def, Nat.odd_iff]
  have hx := pellNatPair_snd_eq_pellX r
  have hmod := pellX_mod_four r
  omega

/-- Lower bound $13 \le M_r$ for all $r \in \mathbb{N}$. -/
theorem thirteen_le_counterexampleM (r : ℕ) : 13 ≤ counterexampleM r := by
  rw [counterexampleM_def]
  have hx := pellNatPair_snd_eq_pellX r
  have hge := pellX_ge_25 r
  omega

/-- Lower bound $3 \le M_r$ for all $r \in \mathbb{N}$. -/
theorem three_le_counterexampleM (r : ℕ) : 3 ≤ counterexampleM r := by
  have h13 := thirteen_le_counterexampleM r
  omega

/-- Positivity $u_r > 0$ for all $r \in \mathbb{N}$. -/
theorem counterexampleU_pos (r : ℕ) : 0 < counterexampleU r := by
  rw [counterexampleU_def]
  have hy := pellNatPair_fst_eq_pellY r
  have hx := pellNatPair_snd_eq_pellX r
  have hgap := pellY_sub_pellX_gt_fourteen r
  have hymod := pellY_mod_four r
  have hxmod := pellX_mod_four r
  omega

private lemma pell_from_counterexample (r : ℕ) :
    2 * (counterexampleM r : ℤ) - 1 = pellX r ∧
      2 * (counterexampleU r : ℤ) + 2 * (counterexampleM r : ℤ) + 13 = pellY r := by
  have hy := pellNatPair_fst_eq_pellY r
  have hx := pellNatPair_snd_eq_pellX r
  have hgap := pellY_sub_pellX_gt_fourteen r
  have hymod := pellY_mod_four r
  have hxmod := pellX_mod_four r
  rw [counterexampleM_def, counterexampleU_def]
  omega

/-- Every pair $(u_r, M_r)$ satisfies $(8 + u_r + M_r)^2 = 16 + 3 u_r + 3 M_r^2$. -/
theorem counterexample_sq_eq (r : ℕ) :
    (8 + counterexampleU r + counterexampleM r) ^ 2 =
      16 + 3 * counterexampleU r + 3 * counterexampleM r ^ 2 := by
  obtain ⟨hX, hY⟩ := pell_from_counterexample r
  have hpell :
      (2 * (counterexampleU r : ℤ) + 2 * (counterexampleM r : ℤ) + 13) ^ 2 -
        3 * (2 * (counterexampleM r : ℤ) - 1) ^ 2 = -26 := by
    rw [hX, hY]
    exact pellY_sq_sub_three_mul_pellX_sq r
  have hZ :
      (8 + (counterexampleU r : ℤ) + (counterexampleM r : ℤ)) ^ 2 =
        16 + 3 * (counterexampleU r : ℤ) + 3 * (counterexampleM r : ℤ) ^ 2 :=
    (sq_cancellation_iff_negative_pell (counterexampleU r) (counterexampleM r)).mpr hpell
  exact_mod_cast hZ

/-- The sequence $(M_r)_{r \in \mathbb{N}}$ is strictly increasing. -/
theorem counterexampleM_strictMono : StrictMono counterexampleM := fun a b hab ↦ by
  have ha := (pell_from_counterexample a).1
  have hb := (pell_from_counterexample b).1
  have hlt := pellX_strictMono hab
  omega

/-- The pairs $(u_r, M_r)$ are pairwise distinct for $r \in \mathbb{N}$. -/
theorem counterexamplePair_injective :
    Function.Injective (fun r ↦ (counterexampleU r, counterexampleM r)) := fun _ _ hab ↦
  counterexampleM_strictMono.injective (congrArg Prod.snd hab)

end Papers.arxiv_2608_02085
