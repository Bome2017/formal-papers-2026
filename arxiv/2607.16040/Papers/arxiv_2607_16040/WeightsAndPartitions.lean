module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El'mira Yu. Kalimulina, "A gap theorem for
   non-trivial maximal intersecting families and an exact weighted asymptotic",
   arXiv:2607.16040, https://arxiv.org/abs/2607.16040v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16040.Defs

/-!
# Weight Exponents, Partition Functions, and Gibbs Measure

This module defines the $Q$-ary and $B$-parameter weight exponents (`Lambda_Q`, `Lambda_B`,
`Lambda`), site weights (`w_B`, `w`), independent-set partition functions (`W_B`, `Z_cap_B`,
`R_B`, `W`, `Z_cap`, `R`), extremal exponent (`M_star_B`, `M_star`), and Gibbs probability
measure (`gibbsProb`) on `intFam n`, together with their algebraic identities and specialisation
to `mu_p`.

## Main declarations

- **Weight exponents**: `Lambda_Q`, `Lambda_B`, `Lambda`, `Lambda_Q_eq_cast_mul_mu_p`,
  `Lambda_B_eq_cast_mul_mu_p`, `Lambda_eq_cast_mul_mu_p`, `Lambda_B_oneFlipStar`,
  `Lambda_oneFlipStar`.
- **Site weights and partition functions**: `w_B`, `w`, `W_B`, `Z_cap_B`, `R_B`, `W`, `Z_cap`,
  `R`, `M_star_B`, `M_star`, `one_add_w_B_eq_pow`, `prod_one_add_w_B_eq_pow_Lambda_B`,
  `sum_powerset_prod_w_B_eq_pow_Lambda_B`, `W_B_eq_Z_cap_B_add_R_B`, `W_eq_Z_cap_add_R`,
  `W_eq_weightedIndepPoly`.
- **Gibbs distribution**: `gibbsProb`, `sum_gibbsProb_eq_one`,
  `sum_gibbsProb_kernelFree_eq_R_div_W`.

## Source correspondence

- Section 1.2: `Lambda_Q`.
- Section 1.3: `w`, `W`, `Z_cap`, `R`, `Lambda`, `M_star`, `gibbsProb`.
- Section 5.3: `w_B`, `W_B`, `Z_cap_B`, `R_B`, `Lambda_B`, `M_star_B`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_16040

open scoped Finset

section WeightsAndPartitions

/-- The $Q$-ary weight exponent
$\Lambda_Q(\mathcal{F}) = \sum_{S \in \mathcal{F}} (Q - 1)^{n - |S|}$. -/
def Lambda_Q (n Q : ℕ) (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ∑ S ∈ ℱ, (Q - 1) ^ (n - #S)

/-- Definitional unfolding of `Lambda_Q`. -/
lemma Lambda_Q_def (n Q : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Lambda_Q n Q ℱ = ∑ S ∈ ℱ, (Q - 1) ^ (n - #S) := rfl

/-- Empty family has `Lambda_Q` equal to `0`. -/
@[simp]
lemma Lambda_Q_empty (n Q : ℕ) : Lambda_Q n Q ∅ = 0 := by simp [Lambda_Q_def]

/-- Singleton family has `Lambda_Q` equal to `(Q - 1) ^ (n - #S)`. -/
@[simp]
lemma Lambda_Q_singleton (n Q : ℕ) (S : Finset (Fin n)) :
    Lambda_Q n Q {S} = (Q - 1) ^ (n - #S) := by simp [Lambda_Q_def]

/-- Additivity of `Lambda_Q` on disjoint families. -/
lemma Lambda_Q_union_of_disjoint (n Q : ℕ) {ℱ 𝒢 : Finset (Finset (Fin n))} (hd : Disjoint ℱ 𝒢) :
    Lambda_Q n Q (ℱ ∪ 𝒢) = Lambda_Q n Q ℱ + Lambda_Q n Q 𝒢 := by
  rw [Lambda_Q_def, Lambda_Q_def, Lambda_Q_def, Finset.sum_union hd]

/-- Monotonicity of `Lambda_Q`. -/
lemma Lambda_Q_mono (n Q : ℕ) {ℱ 𝒢 : Finset (Finset (Fin n))} (h : ℱ ⊆ 𝒢) :
    Lambda_Q n Q ℱ ≤ Lambda_Q n Q 𝒢 :=
  Finset.sum_le_sum_of_subset h

/-- For $1 \le Q$, $\Lambda_Q(\mathcal{F}) = Q^n \mu_{1/Q}(\mathcal{F})$. -/
theorem Lambda_Q_eq_cast_mul_mu_p {n Q : ℕ} (hQ : 1 ≤ Q) (ℱ : Finset (Finset (Fin n))) :
    (Lambda_Q n Q ℱ : ℝ) = (Q : ℝ) ^ n * mu_p n (1 / (Q : ℝ)) ℱ := by
  have hQ0 : (Q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Lambda_Q_def, mu_p_eq_sum, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hcard : #S ≤ n := by simpa using S.card_le_univ
  have hpow : (Q : ℝ) ^ n = (Q : ℝ) ^ #S * (Q : ℝ) ^ (n - #S) := by
    rw [← pow_add, Nat.add_sub_of_le hcard]
  rw [hpow, Nat.cast_pow, Nat.cast_sub hQ, Nat.cast_one]
  calc
    ((Q : ℝ) - 1) ^ (n - #S)
      = ((Q : ℝ) * (1 / (Q : ℝ))) ^ #S * ((Q : ℝ) * (1 - 1 / (Q : ℝ))) ^ (n - #S) := by
        rw [mul_one_div_cancel hQ0, one_pow, one_mul, mul_sub, mul_one, mul_one_div_cancel hQ0]
    _ = (Q : ℝ) ^ #S * (Q : ℝ) ^ (n - #S) *
          ((1 / (Q : ℝ)) ^ #S * (1 - 1 / (Q : ℝ)) ^ (n - #S)) := by
        rw [mul_pow, mul_pow]; ring

/-- The $B$-parameter weight exponent
$\Lambda_B(\mathcal{F}) = \sum_{S \in \mathcal{F}} B^{n - |S|}$. -/
def Lambda_B (n B : ℕ) (ℱ : Finset (Finset (Fin n))) : ℕ :=
  ∑ S ∈ ℱ, B ^ (n - #S)

/-- Definitional unfolding of `Lambda_B`. -/
lemma Lambda_B_def (n B : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Lambda_B n B ℱ = ∑ S ∈ ℱ, B ^ (n - #S) := rfl

/-- `Lambda_B n B ℱ` equals `Lambda_Q n (B + 1) ℱ`. -/
lemma Lambda_B_eq_Lambda_Q (n B : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Lambda_B n B ℱ = Lambda_Q n (B + 1) ℱ := by simp [Lambda_B_def, Lambda_Q_def]

/-- Empty family has `Lambda_B` equal to `0`. -/
@[simp]
lemma Lambda_B_empty (n B : ℕ) : Lambda_B n B ∅ = 0 := by simp [Lambda_B_def]

/-- Singleton family has `Lambda_B` equal to `B ^ (n - #S)`. -/
@[simp]
lemma Lambda_B_singleton (n B : ℕ) (S : Finset (Fin n)) :
    Lambda_B n B {S} = B ^ (n - #S) := by simp [Lambda_B_def]

/-- Additivity of `Lambda_B` on disjoint families. -/
lemma Lambda_B_union_of_disjoint (n B : ℕ) {ℱ 𝒢 : Finset (Finset (Fin n))} (hd : Disjoint ℱ 𝒢) :
    Lambda_B n B (ℱ ∪ 𝒢) = Lambda_B n B ℱ + Lambda_B n B 𝒢 := by
  rw [Lambda_B_def, Lambda_B_def, Lambda_B_def, Finset.sum_union hd]

/-- Insertion formula for `Lambda_B`. -/
lemma Lambda_B_insert (n B : ℕ) {S : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    (hS : S ∉ ℱ) : Lambda_B n B (insert S ℱ) = B ^ (n - #S) + Lambda_B n B ℱ := by
  rw [Lambda_B_def, Lambda_B_def, Finset.sum_insert hS]

/-- Monotonicity of `Lambda_B`. -/
lemma Lambda_B_mono (n B : ℕ) {ℱ 𝒢 : Finset (Finset (Fin n))} (h : ℱ ⊆ 𝒢) :
    Lambda_B n B ℱ ≤ Lambda_B n B 𝒢 :=
  Finset.sum_le_sum_of_subset h

/-- Specialisation identity $\Lambda_B(\mathcal{F}) = (B + 1)^n \mu_{1/(B+1)}(\mathcal{F})$. -/
theorem Lambda_B_eq_cast_mul_mu_p (n B : ℕ) (ℱ : Finset (Finset (Fin n))) :
    (Lambda_B n B ℱ : ℝ) = ((B + 1 : ℕ) : ℝ) ^ n * mu_p n (1 / ((B + 1 : ℕ) : ℝ)) ℱ := by
  rw [Lambda_B_eq_Lambda_Q, Lambda_Q_eq_cast_mul_mu_p (Nat.succ_pos B)]

/-- The weight exponent $\Lambda(\mathcal{F}) = \sum_{S \in \mathcal{F}} 2^{n - |S|}$. -/
def Lambda (n : ℕ) (ℱ : Finset (Finset (Fin n))) : ℕ :=
  Lambda_B n 2 ℱ

/-- Definitional unfolding of `Lambda`. -/
lemma Lambda_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Lambda n ℱ = Lambda_B n 2 ℱ := rfl

/-- `Lambda n ℱ` equals `Lambda_B n 2 ℱ`. -/
lemma Lambda_eq_Lambda_B (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Lambda n ℱ = Lambda_B n 2 ℱ := rfl

/-- Explicit sum formula for `Lambda`. -/
lemma Lambda_eq_sum (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    Lambda n ℱ = ∑ S ∈ ℱ, 2 ^ (n - #S) := rfl

/-- Specialisation identity $\Lambda(\mathcal{F}) = 3^n \mu_{1/3}(\mathcal{F})$. -/
theorem Lambda_eq_cast_mul_mu_p (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    (Lambda n ℱ : ℝ) = (3 : ℝ) ^ n * mu_p n (1 / 3 : ℝ) ℱ := by
  rw [Lambda_eq_Lambda_B]
  simpa using Lambda_B_eq_cast_mul_mu_p n 2 ℱ

/-- Empty family has `Lambda` equal to `0`. -/
@[simp]
lemma Lambda_empty (n : ℕ) : Lambda n ∅ = 0 := by simp [Lambda_def]

/-- Singleton family has `Lambda` equal to `2 ^ (n - #S)`. -/
@[simp]
lemma Lambda_singleton (n : ℕ) (S : Finset (Fin n)) :
    Lambda n {S} = 2 ^ (n - #S) := by simp [Lambda_def]

/-- Additivity of `Lambda` on disjoint families. -/
lemma Lambda_union_of_disjoint (n : ℕ) {ℱ 𝒢 : Finset (Finset (Fin n))} (hd : Disjoint ℱ 𝒢) :
    Lambda n (ℱ ∪ 𝒢) = Lambda n ℱ + Lambda n 𝒢 :=
  Lambda_B_union_of_disjoint n 2 hd

/-- Insertion formula for `Lambda`. -/
lemma Lambda_insert (n : ℕ) {S : Finset (Fin n)} {ℱ : Finset (Finset (Fin n))}
    (hS : S ∉ ℱ) : Lambda n (insert S ℱ) = 2 ^ (n - #S) + Lambda n ℱ :=
  Lambda_B_insert n 2 hS

/-- Monotonicity of `Lambda`. -/
lemma Lambda_mono (n : ℕ) {ℱ 𝒢 : Finset (Finset (Fin n))} (h : ℱ ⊆ 𝒢) :
    Lambda n ℱ ≤ Lambda n 𝒢 :=
  Lambda_B_mono n 2 h

/-- The $B$-parameter site weight $w_B(S) = B^{B^{n - |S|}} - 1$. -/
def w_B (n B : ℕ) (S : Finset (Fin n)) : ℕ :=
  B ^ (B ^ (n - #S)) - 1

/-- Definitional unfolding of `w_B`. -/
lemma w_B_def (n B : ℕ) (S : Finset (Fin n)) :
    w_B n B S = B ^ (B ^ (n - #S)) - 1 := rfl

/-- The site weight $w(S) = 2^{2^{n - |S|}} - 1$. -/
def w (n : ℕ) (S : Finset (Fin n)) : ℕ :=
  w_B n 2 S

/-- Definitional unfolding of `w`. -/
lemma w_def (n : ℕ) (S : Finset (Fin n)) : w n S = w_B n 2 S := rfl

/-- `w n S` equals `w_B n 2 S`. -/
lemma w_eq_w_B (n : ℕ) (S : Finset (Fin n)) : w n S = w_B n 2 S := rfl

/-- For $1 \le B$, $1 + w_B(S) = B^{B^{n - |S|}}$. -/
theorem one_add_w_B_eq_pow {n B : ℕ} (hB : 1 ≤ B) (S : Finset (Fin n)) :
    1 + w_B n B S = B ^ (B ^ (n - #S)) := by
  rw [w_B_def, add_comm]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ hB)

/-- $1 + w(S) = 2^{2^{n - |S|}}$. -/
theorem one_add_w_eq_pow (n : ℕ) (S : Finset (Fin n)) :
    1 + w n S = 2 ^ (2 ^ (n - #S)) :=
  one_add_w_B_eq_pow (by decide) S

/-- For $1 \le B$, $\prod_{S \in \mathcal{F}} (1 + w_B(S)) = B^{\Lambda_B(\mathcal{F})}$. -/
theorem prod_one_add_w_B_eq_pow_Lambda_B {n B : ℕ} (hB : 1 ≤ B)
    (ℱ : Finset (Finset (Fin n))) :
    ∏ S ∈ ℱ, (1 + w_B n B S) = B ^ Lambda_B n B ℱ := by
  calc
    ∏ S ∈ ℱ, (1 + w_B n B S)
      = ∏ S ∈ ℱ, B ^ (B ^ (n - #S)) :=
        Finset.prod_congr rfl fun S _ ↦ one_add_w_B_eq_pow hB S
    _ = B ^ ∑ S ∈ ℱ, B ^ (n - #S) := Finset.prod_pow_eq_pow_sum _ _ _
    _ = B ^ Lambda_B n B ℱ := rfl

/-- $\prod_{S \in \mathcal{F}} (1 + w(S)) = 2^{\Lambda(\mathcal{F})}$. -/
theorem prod_one_add_w_eq_pow_Lambda (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    ∏ S ∈ ℱ, (1 + w n S) = 2 ^ Lambda n ℱ :=
  prod_one_add_w_B_eq_pow_Lambda_B (by decide) ℱ

/-- For $1 \le B$, the total weight of all subfamilies of $\mathcal{F}$ is
$B^{\Lambda_B(\mathcal{F})}$. -/
theorem sum_powerset_prod_w_B_eq_pow_Lambda_B {n B : ℕ} (hB : 1 ≤ B)
    (ℱ : Finset (Finset (Fin n))) :
    ∑ 𝒢 ∈ ℱ.powerset, ∏ S ∈ 𝒢, w_B n B S = B ^ Lambda_B n B ℱ := by
  rw [← prod_one_add_w_B_eq_pow_Lambda_B hB ℱ]
  simpa only [add_comm, mul_one, one_mul] using (Finset.prod_one_add (s := ℱ) (f := w_B n B)).symm

/-- The total weight of all subfamilies of $\mathcal{F}$ is $2^{\Lambda(\mathcal{F})}$. -/
theorem sum_powerset_prod_w_eq_pow_Lambda (n : ℕ) (ℱ : Finset (Finset (Fin n))) :
    ∑ 𝒢 ∈ ℱ.powerset, ∏ S ∈ 𝒢, w n S = 2 ^ Lambda n ℱ :=
  sum_powerset_prod_w_B_eq_pow_Lambda_B (by decide) ℱ

/-- The $B$-parameter weighted independent-set polynomial $W_B(n) = Z(D_n, w_B)$. -/
noncomputable def W_B (n B : ℕ) : ℕ :=
  ∑ ℱ ∈ intFam n, ∏ S ∈ ℱ, w_B n B S

/-- Definitional unfolding of `W_B`. -/
lemma W_B_def (n B : ℕ) :
    W_B n B = ∑ ℱ ∈ intFam n, ∏ S ∈ ℱ, w_B n B S := rfl

/-- The kernel-bearing contribution $Z_\cap^{(B)}(n)$ to $W_B(n)$. -/
noncomputable def Z_cap_B (n B : ℕ) : ℕ :=
  ∑ ℱ ∈ (intFam n).filter (IsKernelBearing n), ∏ S ∈ ℱ, w_B n B S

/-- Definitional unfolding of `Z_cap_B`. -/
lemma Z_cap_B_def (n B : ℕ) :
    Z_cap_B n B = ∑ ℱ ∈ (intFam n).filter (IsKernelBearing n), ∏ S ∈ ℱ, w_B n B S := rfl

/-- The kernel-free contribution $R_B(n)$ to $W_B(n)$. -/
noncomputable def R_B (n B : ℕ) : ℕ :=
  ∑ ℱ ∈ kernelFreeIntFam n, ∏ S ∈ ℱ, w_B n B S

/-- Definitional unfolding of `R_B`. -/
lemma R_B_def (n B : ℕ) :
    R_B n B = ∑ ℱ ∈ kernelFreeIntFam n, ∏ S ∈ ℱ, w_B n B S := rfl

/-- Partition identity $W_B(n) = Z_\cap^{(B)}(n) + R_B(n)$. -/
theorem W_B_eq_Z_cap_B_add_R_B (n B : ℕ) :
    W_B n B = Z_cap_B n B + R_B n B := by
  rw [W_B_def, Z_cap_B_def, R_B_def, kernelFreeIntFam_def]
  exact (Finset.sum_filter_add_sum_filter_not (intFam n) (IsKernelBearing n)
    fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S).symm

/-- Every `W_B n B` is at least `1` (from the empty family). -/
lemma one_le_W_B (n B : ℕ) : 1 ≤ W_B n B := by
  rw [W_B_def]
  have hle : (∏ S ∈ (∅ : Finset (Finset (Fin n))), w_B n B S) ≤
      ∑ ℱ ∈ intFam n, ∏ S ∈ ℱ, w_B n B S :=
    Finset.single_le_sum (f := fun ℱ ↦ ∏ S ∈ ℱ, w_B n B S)
      (fun _ _ ↦ Nat.zero_le _) (empty_mem_intFam n)
  simpa using hle

/-- The weighted independent-set polynomial $W(n) = Z(D_n, w)$. -/
noncomputable def W (n : ℕ) : ℕ := W_B n 2

/-- Definitional unfolding of `W`. -/
lemma W_def (n : ℕ) : W n = W_B n 2 := rfl

/-- `W n` equals `W_B n 2`. -/
lemma W_eq_W_B (n : ℕ) : W n = W_B n 2 := rfl

/-- The kernel-bearing contribution $Z_\cap(n)$ to $W(n)$. -/
noncomputable def Z_cap (n : ℕ) : ℕ := Z_cap_B n 2

/-- Definitional unfolding of `Z_cap`. -/
lemma Z_cap_def (n : ℕ) : Z_cap n = Z_cap_B n 2 := rfl

/-- `Z_cap n` equals `Z_cap_B n 2`. -/
lemma Z_cap_eq_Z_cap_B (n : ℕ) : Z_cap n = Z_cap_B n 2 := rfl

/-- The kernel-free contribution $R(n)$ to $W(n)$. -/
noncomputable def R (n : ℕ) : ℕ := R_B n 2

/-- Definitional unfolding of `R`. -/
lemma R_def (n : ℕ) : R n = R_B n 2 := rfl

/-- `R n` equals `R_B n 2`. -/
lemma R_eq_R_B (n : ℕ) : R n = R_B n 2 := rfl

/-- Partition identity $W(n) = Z_\cap(n) + R(n)$. -/
theorem W_eq_Z_cap_add_R (n : ℕ) : W n = Z_cap n + R n :=
  W_B_eq_Z_cap_B_add_R_B n 2

/-- `W n` is strictly positive for every `n`. -/
lemma W_pos (n : ℕ) : 0 < W n := by
  rw [W_def]
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_W_B n 2)

/-- `W(n)` equals the weighted independent-set sum over `(disjointnessGraph n).indepFinsets`. -/
theorem W_eq_weightedIndepPoly (n : ℕ) :
    W n = ∑ I ∈ (disjointnessGraph n).indepFinsets, ∏ S ∈ I, w n S.1 := by
  rw [W_def, W_B_def]
  symm
  rw [← Finset.sum_coe_sort ((disjointnessGraph n).indepFinsets),
    ← Finset.sum_coe_sort (intFam n)]
  refine Fintype.sum_equiv (indepFinsetsEquivIntFam n) _ _ fun I ↦ ?_
  dsimp only [indepFinsetsEquivIntFam_apply, w_eq_w_B]
  rw [Finset.prod_map]
  rfl

/-- The extremal exponent $M_n^*(B) = (B + 1)^{n - 1} - B^{n - 1} + B$. -/
def M_star_B (n B : ℕ) : ℕ :=
  (B + 1) ^ (n - 1) - B ^ (n - 1) + B

/-- Definitional unfolding of `M_star_B`. -/
lemma M_star_B_def (n B : ℕ) :
    M_star_B n B = (B + 1) ^ (n - 1) - B ^ (n - 1) + B := rfl

/-- The extremal exponent $M_n^* = 3^{n - 1} - 2^{n - 1} + 2$. -/
def M_star (n : ℕ) : ℕ := M_star_B n 2

/-- Definitional unfolding of `M_star`. -/
lemma M_star_def (n : ℕ) : M_star n = M_star_B n 2 := rfl

/-- `M_star n` equals `M_star_B n 2`. -/
lemma M_star_eq_M_star_B (n : ℕ) : M_star n = M_star_B n 2 := rfl

/-- Explicit closed form $M_n^* = 3^{n - 1} - 2^{n - 1} + 2$. -/
lemma M_star_eq (n : ℕ) : M_star n = 3 ^ (n - 1) - 2 ^ (n - 1) + 2 := rfl

/-- For $2 \le n$, $\Lambda_B(\mathcal{F}_a^*) = M_n^*(B)$. -/
theorem Lambda_B_oneFlipStar {n B : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    Lambda_B n B (oneFlipStar n a) = M_star_B n B := by
  have hreal : (Lambda_B n B (oneFlipStar n a) : ℝ) = (M_star_B n B : ℝ) := by
    have hp : (1 / ((B + 1 : ℕ) : ℝ)) = 1 / ((B : ℝ) + 1) := by push_cast; rfl
    have hb : (B : ℝ) + 1 ≠ 0 := by positivity
    have hq : 1 - (1 / ((B : ℝ) + 1)) = (B : ℝ) / ((B : ℝ) + 1) := by field_simp; ring
    rw [Lambda_B_eq_cast_mul_mu_p, hp, mu_p_oneFlipStar hn, hq]
    have hpow1 : ((B : ℝ) + 1) ^ n = ((B : ℝ) + 1) * ((B : ℝ) + 1) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hle : B ^ (n - 1) ≤ (B + 1) ^ (n - 1) := Nat.pow_le_pow_left (Nat.le_succ B) _
    rw [M_star_B_def]
    simp only [Nat.cast_add, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_one]
    rw [hpow1]
    have hinv : (1 / ((B : ℝ) + 1)) ^ (n - 1) * ((B : ℝ) + 1) ^ (n - 1) = 1 := by
      rw [← mul_pow, one_div_mul_cancel hb, one_pow]
    have hdiv :
        ((B : ℝ) / ((B : ℝ) + 1)) ^ (n - 1) * ((B : ℝ) + 1) ^ (n - 1) = (B : ℝ) ^ (n - 1) := by
      rw [← mul_pow, div_mul_cancel₀ _ hb]
    calc
      ((B : ℝ) + 1) * ((B : ℝ) + 1) ^ (n - 1) *
          (1 / ((B : ℝ) + 1) - 1 / ((B : ℝ) + 1) * ((B : ℝ) / ((B : ℝ) + 1)) ^ (n - 1) +
            (B : ℝ) / ((B : ℝ) + 1) * (1 / ((B : ℝ) + 1)) ^ (n - 1))
        = ((B : ℝ) + 1) ^ (n - 1) -
            ((B : ℝ) / ((B : ℝ) + 1)) ^ (n - 1) * ((B : ℝ) + 1) ^ (n - 1) +
            (B : ℝ) * ((1 / ((B : ℝ) + 1)) ^ (n - 1) * ((B : ℝ) + 1) ^ (n - 1)) := by
          field_simp [hb]
      _ = ((B : ℝ) + 1) ^ (n - 1) - (B : ℝ) ^ (n - 1) + (B : ℝ) := by
          rw [hdiv, hinv, mul_one]
  exact Nat.cast_injective hreal

/-- For $2 \le n$, $\Lambda(\mathcal{F}_a^*) = M_n^*$. -/
theorem Lambda_oneFlipStar {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    Lambda n (oneFlipStar n a) = M_star n :=
  Lambda_B_oneFlipStar hn a

/-- The Gibbs probability $\mathbb{P}_n(\mathcal{F}) = \prod_{S \in \mathcal{F}} w(S) / W(n)$
for $\mathcal{F} \in \mathrm{Int}_n$ and $0$ otherwise. -/
noncomputable def gibbsProb (n : ℕ) (ℱ : Finset (Finset (Fin n))) : ℝ :=
  by classical exact if ℱ ∈ intFam n then (∏ S ∈ ℱ, (w n S : ℝ)) / (W n : ℝ) else 0

/-- Definitional unfolding of `gibbsProb`. -/
lemma gibbsProb_def (n : ℕ) (ℱ : Finset (Finset (Fin n))) [Decidable (ℱ ∈ intFam n)] :
    gibbsProb n ℱ = if ℱ ∈ intFam n then (∏ S ∈ ℱ, (w n S : ℝ)) / (W n : ℝ) else 0 := by
  classical
  simp only [gibbsProb]
  split_ifs <;> rfl

/-- Gibbs probability on an intersecting family. -/
@[simp]
lemma gibbsProb_of_mem_intFam {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∈ intFam n) :
    gibbsProb n ℱ = (∏ S ∈ ℱ, (w n S : ℝ)) / (W n : ℝ) := by
  classical
  rw [gibbsProb_def]
  split_ifs
  · rfl

/-- Gibbs probability outside `intFam n` is `0`. -/
@[simp]
lemma gibbsProb_of_notMem_intFam {n : ℕ} {ℱ : Finset (Finset (Fin n))} (hℱ : ℱ ∉ intFam n) :
    gibbsProb n ℱ = 0 := by
  classical
  rw [gibbsProb_def]
  split_ifs
  · rfl

/-- Every Gibbs probability is nonnegative. -/
lemma gibbsProb_nonneg (n : ℕ) (ℱ : Finset (Finset (Fin n))) : 0 ≤ gibbsProb n ℱ := by
  classical
  rw [gibbsProb_def]
  split_ifs
  · positivity
  · exact le_rfl

/-- The Gibbs probabilities sum to `1` over `intFam n`. -/
theorem sum_gibbsProb_eq_one (n : ℕ) :
    ∑ ℱ ∈ intFam n, gibbsProb n ℱ = 1 := by
  have hWpos : (W n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (W_pos n).ne'
  calc
    ∑ ℱ ∈ intFam n, gibbsProb n ℱ
      = ∑ ℱ ∈ intFam n, (∏ S ∈ ℱ, (w n S : ℝ)) * (W n : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun ℱ hℱ ↦ by rw [gibbsProb_of_mem_intFam hℱ, div_eq_mul_inv]
    _ = (∑ ℱ ∈ intFam n, ∏ S ∈ ℱ, (w n S : ℝ)) * (W n : ℝ)⁻¹ := (Finset.sum_mul _ _ _).symm
    _ = (W n : ℝ) * (W n : ℝ)⁻¹ := by
        congr 1
        rw [W_def, W_B_def, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
        rw [Nat.cast_prod]
        rfl
    _ = 1 := mul_inv_cancel₀ hWpos

/-- The total Gibbs probability of all kernel-free intersecting families equals $R(n) / W(n)$. -/
theorem sum_gibbsProb_kernelFree_eq_R_div_W (n : ℕ) :
    ∑ ℱ ∈ kernelFreeIntFam n, gibbsProb n ℱ = (R n : ℝ) / (W n : ℝ) := by
  calc
    ∑ ℱ ∈ kernelFreeIntFam n, gibbsProb n ℱ
      = ∑ ℱ ∈ kernelFreeIntFam n, (∏ S ∈ ℱ, (w n S : ℝ)) * (W n : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun ℱ hℱ ↦ by
          rw [gibbsProb_of_mem_intFam (mem_kernelFreeIntFam_iff.mp hℱ).1, div_eq_mul_inv]
    _ = (∑ ℱ ∈ kernelFreeIntFam n, ∏ S ∈ ℱ, (w n S : ℝ)) * (W n : ℝ)⁻¹ :=
        (Finset.sum_mul _ _ _).symm
    _ = (R n : ℝ) / (W n : ℝ) := by
        rw [div_eq_mul_inv]
        congr 1
        rw [R_def, R_B_def, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ℱ _ ↦ ?_
        rw [Nat.cast_prod]
        rfl

end WeightsAndPartitions

end Papers.arxiv_2607_16040
