module

public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable

import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Littlewood's Conjecture, Gowers' Hyperbolic Question, and the 2D Kronecker Construction

This module formalizes Section 1 and Section 2, Remark 5 of Frederik Broucke, Máté Matolcsi, and
Szilárd Gy. Révész, *On a question of Gowers related to Littlewood's conjecture*
(`arXiv:2607.27780v2`):

1. **Nearest-integer distance and Littlewood's conjecture**: the fractional-part difference
   bound `distInt_sub_le_abs_fract_sub_fract` for `Real.distInt`, explicit `Filter.atTop`
   boundedness and coboundedness guards (`isBoundedUnder_ge_littlewoodSeq`,
   `isCoboundedUnder_ge_littlewoodSeq`), and the equivalence
   `littlewoodConjecture_iff_forall_liminf_eq_zero` between `TauCeti.LittlewoodConjecture` and
   $\liminf_{n \to \infty} n\,\|n\alpha\|\,\|n\beta\| = 0$.
2. **Hyperbolic product distance and Gowers' Problem 1**: `hyperbolicDist`, global admissibility
   `IsGowersAdmissible`, `GowersQuestion`, asymptotic admissibility
   `IsAsymptoticallyGowersAdmissible`, and `gowersQuestion_of_isAsymptoticallyGowersAdmissible`.
3. **Reduction from Littlewood's conjecture to Gowers' question in dimension $3$**: the explicit
   Kronecker set `littlewoodPointSet`, pairwise hyperbolic separation, and
   `gowersQuestion_three_of_not_littlewoodConjecture` /
   `not_gowersQuestion_three_imp_littlewoodConjecture`.
4. **Two-dimensional Kronecker construction and Hurwitz vs. global constants**:
   `kroneckerPointSet2D`, `exists_kroneckerPointSet2D_admissible_of_badlyApproximable`,
   Hurwitz--Markov tail bounds (`liminf_mul_distInt_le_one_div_sqrt_five`,
   `liminf_mul_distInt_goldenRatio`), repaired tail separation
   `kroneckerPoint2D_goldenRatio_tail_hyperbolicDist_ge` (`tendsto_goldenRatio_tailConstant`), sharp
   golden-ratio constant $(3 - \sqrt{5}) / 2$
   (`exists_mem_kroneckerPointSet2D_goldenRatio_hyperbolicDist_eq`,
   `kroneckerPointSet2D_goldenRatio_hyperbolicDist_ge`,
   `three_sub_sqrt_five_div_two_lt_one_div_sqrt_five`), and universal $2 / 5$ barrier
   (`exists_mem_kroneckerPointSet2D_hyperbolicDist_le_two_div_five`,
   `two_div_five_lt_one_div_sqrt_five`).

## Main declarations

- `Papers.arxiv_2607_27780.distInt_sub_le_abs_fract_sub_fract`,
  `Papers.arxiv_2607_27780.littlewoodConjecture_iff_forall_liminf_eq_zero`.
- `Papers.arxiv_2607_27780.hyperbolicDist`, `Papers.arxiv_2607_27780.IsGowersAdmissible`,
  `Papers.arxiv_2607_27780.GowersQuestion`,
  `Papers.arxiv_2607_27780.IsAsymptoticallyGowersAdmissible`,
  `Papers.arxiv_2607_27780.gowersQuestion_of_isAsymptoticallyGowersAdmissible`.
- `Papers.arxiv_2607_27780.littlewoodPointSet`,
  `Papers.arxiv_2607_27780.gowersQuestion_three_of_not_littlewoodConjecture`,
  `Papers.arxiv_2607_27780.not_gowersQuestion_three_imp_littlewoodConjecture`.
- `Papers.arxiv_2607_27780.kroneckerPointSet2D`,
  `Papers.arxiv_2607_27780.exists_kroneckerPointSet2D_admissible_of_badlyApproximable`,
  `Papers.arxiv_2607_27780.kroneckerPoint2D_goldenRatio_tail_hyperbolicDist_ge`,
  `Papers.arxiv_2607_27780.tendsto_goldenRatio_tailConstant`,
  `Papers.arxiv_2607_27780.three_sub_sqrt_five_div_two_lt_one_div_sqrt_five`,
  `Papers.arxiv_2607_27780.exists_mem_kroneckerPointSet2D_goldenRatio_hyperbolicDist_eq`,
  `Papers.arxiv_2607_27780.kroneckerPointSet2D_goldenRatio_hyperbolicDist_ge`,
  `Papers.arxiv_2607_27780.two_div_five_lt_one_div_sqrt_five`,
  `Papers.arxiv_2607_27780.exists_mem_kroneckerPointSet2D_hyperbolicDist_le_two_div_five`.

## Source correspondence

- `hyperbola_version25-9.tex` (Section 1, lines 104--108):
  `isBoundedUnder_ge_littlewoodSeq`, `isCoboundedUnder_ge_littlewoodSeq`,
  `littlewoodConjecture_iff_forall_liminf_eq_zero`.
- `hyperbola_version25-9.tex` (`\label{Gowers' question}`, lines
  111--114, 122, 169): `hyperbolicDist`, `IsGowersAdmissible`, `GowersQuestion`,
  `gowersQuestion_three_iff`, `IsAsymptoticallyGowersAdmissible`,
  `gowersQuestion_of_isAsymptoticallyGowersAdmissible`.
- `hyperbola_version25-9.tex` (Section 1, lines 116--120,
  $x_k := (k/n, \{k\alpha\}, \{k\beta\})$): `distInt_sub_le_abs_fract_sub_fract`,
  `littlewoodPointSet`, `card_littlewoodPointSet`, `littlewoodPointSet_subset_unitCube`,
  `littlewoodPoint_hyperbolicDist_ge`, `badlyApproximable_of_pos_liminf_littlewoodSeq`,
  `exists_pos_le_littlewoodSeq_of_pos_liminf`,
  `gowersQuestion_three_of_pos_liminf_littlewoodSeq`,
  `gowersQuestion_three_of_not_littlewoodConjecture`,
  `not_gowersQuestion_three_imp_littlewoodConjecture`.
- `hyperbola_version25-9.tex` (Section 2, Remark 5, lines
  181--187): `kroneckerPointSet2D`, `card_kroneckerPointSet2D`,
  `kroneckerPointSet2D_subset_unitCube`,
  `exists_kroneckerPointSet2D_admissible_of_badlyApproximable`,
  `gowersQuestion_two_of_badlyApproximable`, `gowersQuestion_two`,
  `liminf_mul_distInt_le_one_div_sqrt_five`, `liminf_mul_distInt_goldenRatio`,
  `kroneckerPoint2D_goldenRatio_tail_hyperbolicDist_ge`,
  `mem_kroneckerPointSet2D_goldenRatio_and_tail_hyperbolicDist_ge`,
  `tendsto_goldenRatio_tailConstant`,
  `three_sub_sqrt_five_div_two_lt_one_div_sqrt_five`,
  `exists_mem_kroneckerPointSet2D_goldenRatio_hyperbolicDist_eq`,
  `kroneckerPointSet2D_goldenRatio_hyperbolicDist_ge`,
  `isGowersAdmissible_two_three_sub_sqrt_five_div_two`, `two_div_five_lt_one_div_sqrt_five`,
  `exists_mem_kroneckerPointSet2D_hyperbolicDist_le_two_div_five`.

## Formalization Notes

In Section 2, Remark 5 (`hyperbola_version25-9.tex`, lines 181--187, `arXiv:2607.27780v2`), the
$2$-dimensional Kronecker set $X_n = \{(k/n, \{k\alpha\}) : 1 \le k \le n\}$ is described as
asymptotically reaching $c = 1/\sqrt{5}$ at $\alpha = (1 + \sqrt{5})/2$. Because pairwise distances
in $X_n$ range over all distinct $1 \le k < l \le n$ (including small fixed differences $m = l - k$
as $n \to \infty$), global pairwise separation in $X_n$ is governed by
$\inf_{m \ge 1} m\,\|m\alpha\|$ rather than $\liminf_{m \to \infty} m\,\|m\alpha\|$: at
$\alpha = (1 + \sqrt{5})/2$ and every $n \ge 2$, the pair $k = 1, 2$ has exact hyperbolic distance
$((3 - \sqrt{5})/2)/n$ with $(3 - \sqrt{5})/2 < 1/\sqrt{5}$ (matching the sharp lower bound over
all $n \ge 1$); universally over all $\alpha \in \mathbb{R}$ and $n \ge 3$, some distinct pair among
$k \in \{1, 2, 3\}$ has hyperbolic distance at most $(2/5)/n < (1/\sqrt{5})/n$; while $1/\sqrt{5}$
is attained as the Hurwitz--Markov tail constant and as the $M \to \infty$ limit of the separation
lower bound $(1 / (\sqrt{5} + 1 / (2M))) / n$ over pairs with $|l - k| \ge M$.
-/

public section

namespace Papers.arxiv_2607_27780

open Filter

/-! ### 1. Distance to the nearest integer and Littlewood's conjecture -/

private lemma distInt_nat_mul_pos_of_irrational {α : ℝ} (hα : Irrational α) {m : ℕ}
    (hm : 0 < m) : 0 < Real.distInt (m * α) := by
  refine (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦ ?_
  obtain ⟨z, hz⟩ := Real.distInt_eq_zero_iff.mp h0
  exact (hα.natCast_mul hm.ne').ne_int z hz

/-- **Fractional-part difference inequality**: for all $x, y \in \mathbb{R}$,
$\|x - y\| \le |\{x\} - \{y\}|$, where $\{x\} = \mathrm{Int.fract}(x) \in [0, 1)$. -/
theorem distInt_sub_le_abs_fract_sub_fract (x y : ℝ) :
    Real.distInt (x - y) ≤ |Int.fract x - Int.fract y| := by
  calc Real.distInt (x - y)
      ≤ |(x - y) - ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int (x - y) (⌊x⌋ - ⌊y⌋)
    _ = |(x - ⌊x⌋) - (y - ⌊y⌋)| := by push_cast; ring_nf
    _ = |Int.fract x - Int.fract y| := by rw [Int.fract, Int.fract]

/-- Lower boundedness guard (`≥ 0`) along `Filter.atTop` for the Littlewood sequence
$n \mapsto n\,\|n\alpha\|\,\|n\beta\|$. -/
theorem isBoundedUnder_ge_littlewoodSeq (α β : ℝ) :
    IsBoundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (n : ℝ) * Real.distInt (n * α) * Real.distInt (n * β)) :=
  isBoundedUnder_of ⟨0, fun n ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.distInt_nonneg _))
      (Real.distInt_nonneg _)⟩

/-- By Dirichlet's approximation theorem, infinitely many $n \in \mathbb{N}$ satisfy
$n\,\|n\alpha\|\,\|n\beta\| \le 1$ for every pair $\alpha, \beta \in \mathbb{R}$. -/
theorem frequently_littlewoodSeq_le_one (α β : ℝ) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) * Real.distInt (n * α) * Real.distInt (n * β) ≤ 1 := by
  rw [frequently_atTop]
  intro N
  obtain ⟨y, ⟨_, hy_le⟩, hy_gt⟩ := (Real.infinite_setOf_mul_le_one α β).exists_gt N
  exact ⟨y, hy_gt.le, by simpa only [Real.distInt_def] using hy_le⟩

/-- Coboundedness guard along `Filter.atTop` for $n \mapsto n\,\|n\alpha\|\,\|n\beta\|$. -/
theorem isCoboundedUnder_ge_littlewoodSeq (α β : ℝ) :
    IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ ↦ (n : ℝ) * Real.distInt (n * α) * Real.distInt (n * β)) :=
  IsCoboundedUnder.of_frequently_le (frequently_littlewoodSeq_le_one α β)

/-- Nonnegativity of $\liminf_{n \to \infty} n\,\|n\alpha\|\,\|n\beta\|$ for all
$\alpha, \beta \in \mathbb{R}$. -/
theorem liminf_littlewoodSeq_nonneg (α β : ℝ) :
    0 ≤ liminf (fun n : ℕ ↦ (n : ℝ) * Real.distInt (n * α) * Real.distInt (n * β)) atTop :=
  le_liminf_of_le (isCoboundedUnder_ge_littlewoodSeq α β)
    (Eventually.of_forall fun n ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (Real.distInt_nonneg _))
        (Real.distInt_nonneg _))

/-- Unconditional Dirichlet bound $\liminf_{n \to \infty} n\,\|n\alpha\|\,\|n\beta\| \le 1$. -/
theorem liminf_littlewoodSeq_le_one (α β : ℝ) :
    liminf (fun n : ℕ ↦ (n : ℝ) * Real.distInt (n * α) * Real.distInt (n * β)) atTop ≤ 1 :=
  liminf_le_of_frequently_le (frequently_littlewoodSeq_le_one α β)
    (isBoundedUnder_ge_littlewoodSeq α β)

/-- Pointwise equivalence for any fixed pair $(\alpha, \beta) \in \mathbb{R}^2$ between
$\inf_{y \ge 1} y\,\|y\alpha\|\,\|y\beta\| = 0$ and
$\liminf_{n \to \infty} n\,\|n\alpha\|\,\|n\beta\| = 0$. -/
theorem forall_exists_pos_littlewoodSeq_lt_iff_liminf_eq_zero {α β : ℝ} :
    (∀ ε > (0 : ℝ),
        ∃ y : ℕ, 0 < y ∧ (y : ℝ) * Real.distInt (y * α) * Real.distInt (y * β) < ε) ↔
      liminf (fun n : ℕ ↦ (n : ℝ) * Real.distInt (n * α) * Real.distInt (n * β)) atTop = 0 := by
  classical
  refine ⟨fun h ↦ le_antisymm ?_ (liminf_littlewoodSeq_nonneg α β), fun hlim ε hε ↦ ?_⟩
  · by_cases hα : Irrational α
    · by_cases hβ : Irrational β
      · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        refine liminf_le_of_frequently_le ?_ (isBoundedUnder_ge_littlewoodSeq α β)
        rw [frequently_atTop]
        intro N
        let f : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.distInt (k * α) * Real.distInt (k * β)
        let S : Finset ℝ := insert ε ((Finset.Icc 1 N).image f)
        have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
        have hS_pos : ∀ z ∈ S, 0 < z := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz_img
          · exact hε
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hz_img
            have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
            exact mul_pos (mul_pos (Nat.cast_pos.mpr hk_pos)
              (distInt_nat_mul_pos_of_irrational hα hk_pos))
              (distInt_nat_mul_pos_of_irrational hβ hk_pos)
        obtain ⟨y, hy_pos, hy_lt⟩ := h (S.min' hS_ne) ((Finset.lt_min'_iff S hS_ne).mpr hS_pos)
        have hy_gt : N < y := by
          by_contra hy_le
          have hy_mem : f y ∈ S := Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem f (Finset.mem_Icc.mpr ⟨hy_pos, not_lt.mp hy_le⟩))
          exact (Finset.min'_le S _ hy_mem).not_gt hy_lt
        exact ⟨y, hy_gt.le, hy_lt.le.trans (Finset.min'_le S _ (Finset.mem_insert_self _ _))⟩
      · obtain ⟨r, rfl⟩ := not_not.mp hβ
        refine liminf_le_of_frequently_le ?_ (isBoundedUnder_ge_littlewoodSeq α r)
        rw [frequently_atTop]
        intro N
        refine ⟨(N + 1) * r.den,
          (Nat.lt_succ_self N).le.trans (Nat.le_mul_of_pos_right _ r.den_pos), ?_⟩
        rw [Real.distInt_def ((_ : ℝ) * r), r.abs_den_mul_sub_round_eq_zero, mul_zero]
    · obtain ⟨r, rfl⟩ := not_not.mp hα
      refine liminf_le_of_frequently_le ?_ (isBoundedUnder_ge_littlewoodSeq r β)
      rw [frequently_atTop]
      intro N
      refine ⟨(N + 1) * r.den,
        (Nat.lt_succ_self N).le.trans (Nat.le_mul_of_pos_right _ r.den_pos), ?_⟩
      rw [Real.distInt_def ((_ : ℝ) * r), r.abs_den_mul_sub_round_eq_zero, mul_zero, zero_mul]
  · by_contra hno
    push Not at hno
    have hev : ∀ᶠ n : ℕ in atTop,
        ε ≤ (n : ℝ) * Real.distInt (n * α) * Real.distInt (n * β) :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ hno n hn⟩
    have hle := le_liminf_of_le (isCoboundedUnder_ge_littlewoodSeq α β) hev
    rw [hlim] at hle
    exact hle.not_gt hε

/-- **Equivalence between `TauCeti.LittlewoodConjecture` and the `Filter.liminf` formulation**:
Littlewood's conjecture holds if and only if
$\liminf_{n \to \infty} n\,\|n\alpha\|\,\|n\beta\| = 0$ for all $\alpha, \beta \in \mathbb{R}$. -/
theorem littlewoodConjecture_iff_forall_liminf_eq_zero :
    TauCeti.LittlewoodConjecture ↔
      ∀ α β : ℝ,
        liminf (fun n : ℕ ↦ (n : ℝ) * Real.distInt (n * α) * Real.distInt (n * β)) atTop =
          0 := by
  rw [TauCeti.littlewoodConjecture_def]
  simp_rw [← Real.distInt_def]
  exact forall₂_congr fun _ _ ↦ forall_exists_pos_littlewoodSeq_lt_iff_liminf_eq_zero

/-! ### 2. Hyperbolic product distance and Gowers' question -/

/-- Hyperbolic product distance $|\prod_{i=1}^d (x_i - y_i)|$ between $x, y \in \mathbb{R}^d$. -/
def hyperbolicDist {d : ℕ} (x y : Fin d → ℝ) : ℝ := |∏ i : Fin d, (x i - y i)|

/-- Definitional equality for `hyperbolicDist`. -/
theorem hyperbolicDist_def {d : ℕ} (x y : Fin d → ℝ) :
    hyperbolicDist x y = |∏ i : Fin d, (x i - y i)| := by rfl

/-- Factorization of `hyperbolicDist` as the product of coordinatewise distances. -/
theorem hyperbolicDist_eq_prod_abs {d : ℕ} (x y : Fin d → ℝ) :
    hyperbolicDist x y = ∏ i : Fin d, |x i - y i| :=
  Finset.abs_prod Finset.univ fun i ↦ x i - y i

/-- In any positive dimension $d > 0$, `hyperbolicDist x x = 0`. -/
theorem hyperbolicDist_self {d : ℕ} (hd : 0 < d) (x : Fin d → ℝ) : hyperbolicDist x x = 0 := by
  rw [hyperbolicDist_def,
    Finset.prod_eq_zero (Finset.mem_univ (⟨0, hd⟩ : Fin d)) (sub_self _), abs_zero]

/-- Symmetry of `hyperbolicDist`. -/
theorem hyperbolicDist_comm {d : ℕ} (x y : Fin d → ℝ) :
    hyperbolicDist x y = hyperbolicDist y x := by
  simp only [hyperbolicDist_eq_prod_abs, abs_sub_comm]

/-- Nonnegativity of `hyperbolicDist`. -/
theorem hyperbolicDist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ hyperbolicDist x y := abs_nonneg _

/-- Explicit two-coordinate formula for `hyperbolicDist` on $\mathbb{R}^2$. -/
theorem hyperbolicDist_fin_two (x y : Fin 2 → ℝ) :
    hyperbolicDist x y = |(x 0 - y 0) * (x 1 - y 1)| := by
  rw [hyperbolicDist_def, Fin.prod_univ_two]

/-- Explicit three-coordinate formula for `hyperbolicDist` on $\mathbb{R}^3$. -/
theorem hyperbolicDist_fin_three (x y : Fin 3 → ℝ) :
    hyperbolicDist x y = |(x 0 - y 0) * (x 1 - y 1) * (x 2 - y 2)| := by
  rw [hyperbolicDist_def, Fin.prod_univ_three]

/-- Global admissibility of $c \in \mathbb{R}$ in Gowers' question in dimension $d$: $c > 0$ and
every $n \ge 1$ admits an $n$-point subset $X \subseteq [0, 1]^d$ with pairwise `hyperbolicDist`
at least $c / n$. -/
def IsGowersAdmissible (d : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∀ n : ℕ, 0 < n → ∃ X : Finset (Fin d → ℝ),
    X.card = n ∧ (∀ x ∈ X, x ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c / (n : ℝ) ≤ hyperbolicDist x y

/-- Definitional equality for `IsGowersAdmissible`. -/
theorem isGowersAdmissible_def (d : ℕ) (c : ℝ) :
    IsGowersAdmissible d c =
      (0 < c ∧ ∀ n : ℕ, 0 < n → ∃ X : Finset (Fin d → ℝ),
        X.card = n ∧ (∀ x ∈ X, x ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c / (n : ℝ) ≤ hyperbolicDist x y) := by rfl

@[simp, grind =]
theorem isGowersAdmissible_iff {d : ℕ} {c : ℝ} :
    IsGowersAdmissible d c ↔
      0 < c ∧ ∀ n : ℕ, 0 < n → ∃ X : Finset (Fin d → ℝ),
        X.card = n ∧ (∀ x ∈ X, x ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c / (n : ℝ) ≤ hyperbolicDist x y := by rfl

/-- Downward monotonicity of `IsGowersAdmissible` in the positive constant $c$. -/
theorem IsGowersAdmissible.mono {d : ℕ} {c c' : ℝ} (h : IsGowersAdmissible d c)
    (hc' : 0 < c') (hle : c' ≤ c) : IsGowersAdmissible d c' := by
  refine ⟨hc', fun n hn ↦ ?_⟩
  obtain ⟨X, hcard, hcube, hsep⟩ := h.2 n hn
  exact ⟨X, hcard, hcube, fun x hx y hy hxy ↦
    (div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)).trans (hsep x hx y hy hxy)⟩

/-- **Gowers' question in dimension $d$**: existence of $c > 0$ with `IsGowersAdmissible d c`. -/
def GowersQuestion (d : ℕ) : Prop := ∃ c : ℝ, IsGowersAdmissible d c

/-- Definitional equality for `GowersQuestion`. -/
theorem gowersQuestion_def (d : ℕ) :
    GowersQuestion d = (∃ c : ℝ, IsGowersAdmissible d c) := by rfl

@[simp, grind =]
theorem gowersQuestion_iff {d : ℕ} :
    GowersQuestion d ↔ ∃ c : ℝ, IsGowersAdmissible d c := by rfl

/-- Coordinatewise three-dimensional restatement of `GowersQuestion 3`. -/
theorem gowersQuestion_three_iff :
    GowersQuestion 3 ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∃ X : Finset (Fin 3 → ℝ),
        X.card = n ∧ (∀ x ∈ X, ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1) ∧
          ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
            c / (n : ℝ) ≤ |(x 0 - y 0) * (x 1 - y 1) * (x 2 - y 2)| := by
  simp only [gowersQuestion_iff, isGowersAdmissible_iff, hyperbolicDist_fin_three, Set.mem_Icc,
    Pi.le_def, Pi.zero_apply, Pi.one_apply, forall_and]

/-- Asymptotic admissibility of $c \in \mathbb{R}$ in Gowers' question in dimension $d$: $c > 0$
and from some threshold $N_0 \in \mathbb{N}$ onward, every $n \ge N_0$ admits an $n$-point subset
$X \subseteq [0, 1]^d$ with pairwise `hyperbolicDist` at least $c / n$. -/
def IsAsymptoticallyGowersAdmissible (d : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ X : Finset (Fin d → ℝ),
    X.card = n ∧ (∀ x ∈ X, x ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c / (n : ℝ) ≤ hyperbolicDist x y

/-- Definitional equality for `IsAsymptoticallyGowersAdmissible`. -/
theorem isAsymptoticallyGowersAdmissible_def (d : ℕ) (c : ℝ) :
    IsAsymptoticallyGowersAdmissible d c =
      (0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ X : Finset (Fin d → ℝ),
        X.card = n ∧ (∀ x ∈ X, x ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c / (n : ℝ) ≤ hyperbolicDist x y) := by rfl

@[simp, grind =]
theorem isAsymptoticallyGowersAdmissible_iff {d : ℕ} {c : ℝ} :
    IsAsymptoticallyGowersAdmissible d c ↔
      0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∃ X : Finset (Fin d → ℝ),
        X.card = n ∧ (∀ x ∈ X, x ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧
          ∀ x ∈ X, ∀ y ∈ X, x ≠ y → c / (n : ℝ) ≤ hyperbolicDist x y := by rfl

/-- Global admissibility implies asymptotic admissibility (with threshold $N_0 = 1$). -/
theorem IsGowersAdmissible.isAsymptoticallyGowersAdmissible {d : ℕ} {c : ℝ}
    (h : IsGowersAdmissible d c) : IsAsymptoticallyGowersAdmissible d c :=
  ⟨h.1, 1, fun n hn ↦ h.2 n hn⟩

/-- **Bridge from asymptotic admissibility to `GowersQuestion`**: if $c > 0$ is asymptotically
admissible in dimension $d$ from threshold $N_0$, then `GowersQuestion d` holds (with global
constant $c / \max(N_0, 1)$). -/
theorem gowersQuestion_of_isAsymptoticallyGowersAdmissible {d : ℕ} {c : ℝ}
    (h : IsAsymptoticallyGowersAdmissible d c) : GowersQuestion d := by
  obtain ⟨hc, N₀, hN₀⟩ := h
  set M : ℕ := max N₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right N₀ 1)
  have hMR_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hMR_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast hM_pos
  obtain ⟨X_M, hXM_card, hXM_cube, hXM_sep⟩ := hN₀ M (le_max_left N₀ 1)
  refine ⟨c / (M : ℝ), div_pos hc hMR_pos, fun n hn ↦ ?_⟩
  have hnR_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases le_or_gt M n with hMn | hnM
  · obtain ⟨X, hcard, hcube, hsep⟩ := hN₀ n ((le_max_left N₀ 1).trans hMn)
    refine ⟨X, hcard, hcube, fun x hx y hy hxy ↦ ?_⟩
    exact (div_le_div_of_nonneg_right (div_le_self hc.le hMR_ge1) (Nat.cast_nonneg n)).trans
      (hsep x hx y hy hxy)
  · obtain ⟨X, hX_sub, hX_card⟩ :=
      Finset.exists_subset_card_eq (hXM_card ▸ hnM.le : n ≤ X_M.card)
    refine ⟨X, hX_card, fun x hx ↦ hXM_cube x (hX_sub hx), fun x hx y hy hxy ↦ ?_⟩
    exact (div_le_self (div_nonneg hc.le hMR_pos.le) hnR_ge1).trans
      (hXM_sep x (hX_sub hx) y (hX_sub hy) hxy)

/-! ### 3. Section 1 reduction: Littlewood counterexample implies Gowers' question in 3D -/

/-- The $3$-dimensional Kronecker point set
$X_n(\alpha, \beta) = \{(k / n, \{k\alpha\}, \{k\beta\}) : 1 \le k \le n\} \subseteq [0, 1]^3$. -/
noncomputable def littlewoodPointSet (α β : ℝ) (n : ℕ) : Finset (Fin 3 → ℝ) :=
  (Finset.Icc 1 n).image fun k : ℕ ↦ ![(k : ℝ) / n, Int.fract (k * α), Int.fract (k * β)]

/-- Definitional equality for `littlewoodPointSet`. -/
theorem littlewoodPointSet_def (α β : ℝ) (n : ℕ) :
    littlewoodPointSet α β n =
      (Finset.Icc 1 n).image
        fun k : ℕ ↦ ![(k : ℝ) / n, Int.fract (k * α), Int.fract (k * β)] := by rfl

@[simp, grind =]
theorem mem_littlewoodPointSet_iff {α β : ℝ} {n : ℕ} {x : Fin 3 → ℝ} :
    x ∈ littlewoodPointSet α β n ↔
      ∃ k ∈ Finset.Icc 1 n, ![(k : ℝ) / n, Int.fract (k * α), Int.fract (k * β)] = x := by
  classical
  exact Finset.mem_image

private lemma cons_div_eq_imp {d n a b : ℕ} (hn : 0 < n) {u v : Fin d → ℝ}
    (h : Matrix.vecCons ((a : ℝ) / n) u = Matrix.vecCons ((b : ℝ) / n) v) : a = b := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h0 := congr_fun h 0
  simp only [Matrix.cons_val_zero, div_left_inj₀ hn0, Nat.cast_inj] at h0
  exact h0

/-- For every $n > 0$, `littlewoodPointSet α β n` has cardinality $n$. -/
theorem card_littlewoodPointSet {α β : ℝ} {n : ℕ} (hn : 0 < n) :
    (littlewoodPointSet α β n).card = n := by
  classical
  rw [littlewoodPointSet_def,
    Finset.card_image_of_injective _ fun _ _ h ↦ cons_div_eq_imp hn h]
  simp [Nat.card_Icc]

/-- For every $n > 0$, every element of `littlewoodPointSet α β n` lies in $[0, 1]^3$. -/
theorem littlewoodPointSet_subset_unitCube {α β : ℝ} {n : ℕ} (hn : 0 < n) :
    ∀ x ∈ littlewoodPointSet α β n, x ∈ Set.Icc (0 : Fin 3 → ℝ) 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro x hx
  obtain ⟨k, hk, rfl⟩ := mem_littlewoodPointSet_iff.mp hx
  have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact div_nonneg (Nat.cast_nonneg k) hnR.le
    · exact Int.fract_nonneg _
    · exact Int.fract_nonneg _
  · fin_cases i
    · exact (div_le_one hnR).mpr hk_le
    · exact (Int.fract_lt_one _).le
    · exact (Int.fract_lt_one _).le

/-- Pairwise `hyperbolicDist` lower bound for $k < l$ in the $3$-dimensional Kronecker set:
the product distance is at least $((l - k)\,\|(l - k)\alpha\|\,\|(l - k)\beta\|) / n$. -/
theorem littlewoodPoint_hyperbolicDist_ge {α β : ℝ} {n k l : ℕ} (hn : 0 < n) (hkl : k < l) :
    (((l - k : ℕ) : ℝ) * Real.distInt ((l - k : ℕ) * α) * Real.distInt ((l - k : ℕ) * β)) /
        (n : ℝ) ≤
      hyperbolicDist ![(k : ℝ) / n, Int.fract (k * α), Int.fract (k * β)]
        ![(l : ℝ) / n, Int.fract (l * α), Int.fract (l * β)] := by
  rw [hyperbolicDist_comm, hyperbolicDist_fin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, abs_mul]
  set m : ℕ := l - k
  have hmR : ((l : ℝ) - k) = (m : ℝ) := (Nat.cast_sub hkl.le).symm
  have h0 : |(l : ℝ) / n - (k : ℝ) / n| = (m : ℝ) / n := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [← sub_div, hmR, abs_of_nonneg (by positivity)]
  have h1 : Real.distInt ((m : ℝ) * α) ≤ |Int.fract (l * α) - Int.fract (k * α)| := by
    rw [← hmR, sub_mul]
    exact distInt_sub_le_abs_fract_sub_fract (l * α) (k * α)
  have h2 : Real.distInt ((m : ℝ) * β) ≤ |Int.fract (l * β) - Int.fract (k * β)| := by
    rw [← hmR, sub_mul]
    exact distInt_sub_le_abs_fract_sub_fract (l * β) (k * β)
  rw [h0]
  calc ((m : ℝ) * Real.distInt ((m : ℝ) * α) * Real.distInt ((m : ℝ) * β)) / (n : ℝ)
      = ((m : ℝ) / n) * Real.distInt ((m : ℝ) * α) * Real.distInt ((m : ℝ) * β) := by ring
    _ ≤ ((m : ℝ) / n) * |Int.fract (l * α) - Int.fract (k * α)| *
          |Int.fract (l * β) - Int.fract (k * β)| :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
          (Real.distInt_nonneg _) (by positivity)

/-- If $c \le m\,\|m\alpha\|\,\|m\beta\|$ holds for every $m \ge 1$, then distinct points of
`littlewoodPointSet α β n` have `hyperbolicDist` at least $c / n$. -/
theorem littlewoodPointSet_pairwise_hyperbolicDist_ge {α β c : ℝ}
    (h : ∀ m : ℕ, 0 < m → c ≤ (m : ℝ) * Real.distInt (m * α) * Real.distInt (m * β))
    {n : ℕ} (hn : 0 < n) :
    ∀ x ∈ littlewoodPointSet α β n, ∀ y ∈ littlewoodPointSet α β n, x ≠ y →
      c / (n : ℝ) ≤ hyperbolicDist x y := by
  intro x hx y hy hxy
  obtain ⟨k, _, rfl⟩ := mem_littlewoodPointSet_iff.mp hx
  obtain ⟨l, _, rfl⟩ := mem_littlewoodPointSet_iff.mp hy
  have hne : k ≠ l := fun hkl ↦ hxy (by rw [hkl])
  rcases lt_or_gt_of_ne hne with hkl | hlk
  · exact (div_le_div_of_nonneg_right (h (l - k) (Nat.sub_pos_of_lt hkl))
      (Nat.cast_nonneg n)).trans (littlewoodPoint_hyperbolicDist_ge hn hkl)
  · rw [hyperbolicDist_comm]
    exact (div_le_div_of_nonneg_right (h (k - l) (Nat.sub_pos_of_lt hlk))
      (Nat.cast_nonneg n)).trans (littlewoodPoint_hyperbolicDist_ge hn hlk)

/-- Any uniform positive lower bound $c \le m\,\|m\alpha\|\,\|m\beta\|$ ($m \ge 1$) makes $c$
globally admissible in Gowers' $3$-dimensional question via `littlewoodPointSet α β`. -/
theorem isGowersAdmissible_three_of_littlewood_lower_bound {α β c : ℝ} (hc : 0 < c)
    (h : ∀ m : ℕ, 0 < m → c ≤ (m : ℝ) * Real.distInt (m * α) * Real.distInt (m * β)) :
    IsGowersAdmissible 3 c :=
  ⟨hc, fun n hn ↦ ⟨littlewoodPointSet α β n, card_littlewoodPointSet hn,
    littlewoodPointSet_subset_unitCube hn, littlewoodPointSet_pairwise_hyperbolicDist_ge h hn⟩⟩

/-- If $\liminf_{m \to \infty} m\,\|m\alpha\|\,\|m\beta\| > 0$, then both $\alpha$ and $\beta$
are badly approximable (and hence irrational). -/
theorem badlyApproximable_of_pos_liminf_littlewoodSeq {α β : ℝ}
    (h : 0 < liminf (fun m : ℕ ↦ (m : ℝ) * Real.distInt (m * α) * Real.distInt (m * β)) atTop) :
    TauCeti.BadlyApproximable α ∧ TauCeti.BadlyApproximable β := by
  have hne := h.ne'
  refine ⟨?_, ?_⟩
  · by_contra hα
    refine hne (forall_exists_pos_littlewoodSeq_lt_iff_liminf_eq_zero.mp fun ε hε ↦ ?_)
    obtain ⟨y, hy, hyε⟩ := TauCeti.littlewood_of_not_badlyApproximable hα β hε
    exact ⟨y, hy, by simpa only [Real.distInt_def] using hyε⟩
  · by_contra hβ
    refine hne (forall_exists_pos_littlewoodSeq_lt_iff_liminf_eq_zero.mp fun ε hε ↦ ?_)
    obtain ⟨y, hy, hyε⟩ := TauCeti.littlewood_of_not_badlyApproximable hβ α hε
    exact ⟨y, hy, by simpa only [Real.distInt_def, mul_right_comm] using hyε⟩

/-- If $\liminf_{m \to \infty} m\,\|m\alpha\|\,\|m\beta\| > 0$, then there exists $c > 0$ such
that $c \le m\,\|m\alpha\|\,\|m\beta\|$ for all $m \ge 1$. -/
theorem exists_pos_le_littlewoodSeq_of_pos_liminf {α β : ℝ}
    (h : 0 < liminf (fun m : ℕ ↦ (m : ℝ) * Real.distInt (m * α) * Real.distInt (m * β)) atTop) :
    ∃ c > (0 : ℝ),
      ∀ m : ℕ, 0 < m → c ≤ (m : ℝ) * Real.distInt (m * α) * Real.distInt (m * β) := by
  have hnot : ¬(∀ ε > (0 : ℝ), ∃ y : ℕ, 0 < y ∧
      (y : ℝ) * Real.distInt (y * α) * Real.distInt (y * β) < ε) :=
    mt forall_exists_pos_littlewoodSeq_lt_iff_liminf_eq_zero.mp h.ne'
  push Not at hnot
  exact hnot

/-- A counterexample pair $(\alpha, \beta)$ with
$\liminf_{m \to \infty} m\,\|m\alpha\|\,\|m\beta\| > 0$ yields `GowersQuestion 3`. -/
theorem gowersQuestion_three_of_pos_liminf_littlewoodSeq {α β : ℝ}
    (h : 0 < liminf (fun m : ℕ ↦ (m : ℝ) * Real.distInt (m * α) * Real.distInt (m * β)) atTop) :
    GowersQuestion 3 := by
  obtain ⟨c, hc, hle⟩ := exists_pos_le_littlewoodSeq_of_pos_liminf h
  exact ⟨c, isGowersAdmissible_three_of_littlewood_lower_bound hc hle⟩

/-- **Section 1 reduction**: if `TauCeti.LittlewoodConjecture` is false, then `GowersQuestion 3`
has an affirmative answer. -/
theorem gowersQuestion_three_of_not_littlewoodConjecture
    (h : ¬TauCeti.LittlewoodConjecture) : GowersQuestion 3 := by
  rw [littlewoodConjecture_iff_forall_liminf_eq_zero] at h
  push Not at h
  obtain ⟨α, β, hne⟩ := h
  exact gowersQuestion_three_of_pos_liminf_littlewoodSeq
    ((liminf_littlewoodSeq_nonneg α β).lt_of_ne' hne)

/-- Contrapositive of the Section 1 reduction: a negative answer to `GowersQuestion 3` would imply
`TauCeti.LittlewoodConjecture`. -/
theorem not_gowersQuestion_three_imp_littlewoodConjecture
    (h : ¬GowersQuestion 3) : TauCeti.LittlewoodConjecture :=
  not_imp_comm.mp gowersQuestion_three_of_not_littlewoodConjecture h

/-! ### 4. Two-dimensional Kronecker construction, Hurwitz tail bound, and global constants -/

/-- The $2$-dimensional Kronecker point set
$X_n(\alpha) = \{(k / n, \{k\alpha\}) : 1 \le k \le n\} \subseteq [0, 1]^2$. -/
noncomputable def kroneckerPointSet2D (α : ℝ) (n : ℕ) : Finset (Fin 2 → ℝ) :=
  (Finset.Icc 1 n).image fun k : ℕ ↦ ![(k : ℝ) / n, Int.fract (k * α)]

/-- Definitional equality for `kroneckerPointSet2D`. -/
theorem kroneckerPointSet2D_def (α : ℝ) (n : ℕ) :
    kroneckerPointSet2D α n =
      (Finset.Icc 1 n).image fun k : ℕ ↦ ![(k : ℝ) / n, Int.fract (k * α)] := by rfl

@[simp, grind =]
theorem mem_kroneckerPointSet2D_iff {α : ℝ} {n : ℕ} {x : Fin 2 → ℝ} :
    x ∈ kroneckerPointSet2D α n ↔
      ∃ k ∈ Finset.Icc 1 n, ![(k : ℝ) / n, Int.fract (k * α)] = x := by
  classical
  exact Finset.mem_image

/-- For every $n > 0$, `kroneckerPointSet2D α n` has cardinality $n$. -/
theorem card_kroneckerPointSet2D {α : ℝ} {n : ℕ} (hn : 0 < n) :
    (kroneckerPointSet2D α n).card = n := by
  classical
  rw [kroneckerPointSet2D_def,
    Finset.card_image_of_injective _ fun _ _ h ↦ cons_div_eq_imp hn h]
  simp [Nat.card_Icc]

/-- For every $n > 0$, every element of `kroneckerPointSet2D α n` lies in $[0, 1]^2$. -/
theorem kroneckerPointSet2D_subset_unitCube {α : ℝ} {n : ℕ} (hn : 0 < n) :
    ∀ x ∈ kroneckerPointSet2D α n, x ∈ Set.Icc (0 : Fin 2 → ℝ) 1 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  intro x hx
  obtain ⟨k, hk, rfl⟩ := mem_kroneckerPointSet2D_iff.mp hx
  have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i
    · exact div_nonneg (Nat.cast_nonneg k) hnR.le
    · exact Int.fract_nonneg _
  · fin_cases i
    · exact (div_le_one hnR).mpr hk_le
    · exact (Int.fract_lt_one _).le

/-- Symmetric pairwise `hyperbolicDist` lower bound between $2$-dimensional Kronecker points:
for all $k, l \in \mathbb{N}$ and $n > 0$, with $m = |l - k|$, the hyperbolic distance is at
least $(m\,\|m\alpha\|) / n$. -/
theorem kroneckerPoint2D_hyperbolicDist_ge {α : ℝ} {n k l : ℕ} (hn : 0 < n) :
    ((((l : ℤ) - k).natAbs : ℝ) * Real.distInt (((l : ℤ) - k).natAbs * α)) / (n : ℝ) ≤
      hyperbolicDist ![(k : ℝ) / n, Int.fract (k * α)] ![(l : ℝ) / n, Int.fract (l * α)] := by
  rw [hyperbolicDist_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_mul]
  set m : ℕ := ((l : ℤ) - k).natAbs
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_abs : |(k : ℝ) - l| = (m : ℝ) := by
    have hcast : ((m : ℤ) : ℝ) = |((l : ℤ) - k : ℤ)| :=
      congrArg Int.cast (Int.natCast_natAbs ((l : ℤ) - k))
    rw [Int.cast_natCast, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
      abs_sub_comm] at hcast
    exact hcast.symm
  have h0 : |(k : ℝ) / n - (l : ℝ) / n| = (m : ℝ) / n := by
    rw [← sub_div, abs_div, hm_abs, abs_of_pos hnR]
  have hdist_eq : Real.distInt ((m : ℝ) * α) = Real.distInt (((k : ℝ) - l) * α) := by
    rcases le_or_gt l k with hlk | hkl
    · have hsub : (k : ℝ) - l = (m : ℝ) := by
        rw [← hm_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlk))]
      rw [hsub]
    · have hsub : (k : ℝ) - l = -(m : ℝ) := by
        have ha := hm_abs
        rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hkl))] at ha
        linarith
      rw [hsub, neg_mul, Real.distInt_neg]
  have h1 : Real.distInt ((m : ℝ) * α) ≤ |Int.fract (k * α) - Int.fract (l * α)| := by
    rw [hdist_eq, sub_mul]
    exact distInt_sub_le_abs_fract_sub_fract (k * α) (l * α)
  rw [h0]
  calc ((m : ℝ) * Real.distInt ((m : ℝ) * α)) / (n : ℝ)
      = ((m : ℝ) / n) * Real.distInt ((m : ℝ) * α) := by ring
    _ ≤ ((m : ℝ) / n) * |Int.fract (k * α) - Int.fract (l * α)| :=
        mul_le_mul_of_nonneg_left h1 (by positivity)

/-- For every badly approximable slope $\alpha \in \mathbb{R}$, there exists $c > 0$ such that
distinct points in `kroneckerPointSet2D α n` have `hyperbolicDist` at least $c / n$ for all
$n > 0$. -/
theorem exists_kroneckerPointSet2D_admissible_of_badlyApproximable {α : ℝ}
    (hα : TauCeti.BadlyApproximable α) :
    ∃ c > 0, ∀ n : ℕ, 0 < n →
      ∀ x ∈ kroneckerPointSet2D α n, ∀ y ∈ kroneckerPointSet2D α n, x ≠ y →
        c / (n : ℝ) ≤ hyperbolicDist x y := by
  obtain ⟨c, hc, hq⟩ := TauCeti.badlyApproximable_iff.mp hα
  refine ⟨c, hc, fun n hn x hx y hy hxy ↦ ?_⟩
  obtain ⟨k, _, rfl⟩ := mem_kroneckerPointSet2D_iff.mp hx
  obtain ⟨l, _, rfl⟩ := mem_kroneckerPointSet2D_iff.mp hy
  have hm_pos : 0 < ((l : ℤ) - k).natAbs := Int.natAbs_pos.mpr fun h0 ↦ hxy (by
    have hkl : k = l := by omega
    rw [hkl])
  exact (div_le_div_of_nonneg_right
    (by simpa only [← Real.distInt_def] using hq _ hm_pos) (Nat.cast_nonneg n)).trans
    (kroneckerPoint2D_hyperbolicDist_ge hn)

/-- Any badly approximable real number yields an affirmative answer to `GowersQuestion 2` via
`kroneckerPointSet2D`. -/
theorem gowersQuestion_two_of_badlyApproximable {α : ℝ} (hα : TauCeti.BadlyApproximable α) :
    GowersQuestion 2 := by
  obtain ⟨c, hc, hsep⟩ := exists_kroneckerPointSet2D_admissible_of_badlyApproximable hα
  exact ⟨c, hc, fun n hn ↦ ⟨kroneckerPointSet2D α n, card_kroneckerPointSet2D hn,
    kroneckerPointSet2D_subset_unitCube hn, hsep n hn⟩⟩

/-- Unconditional affirmative answer to `GowersQuestion 2` via `kroneckerPointSet2D √2`. -/
theorem gowersQuestion_two : GowersQuestion 2 :=
  gowersQuestion_two_of_badlyApproximable TauCeti.badlyApproximable_sqrt_two

/-- **Hurwitz's upper bound on the $1$-dimensional tail constant**: for every
$\alpha \in \mathbb{R}$, $\liminf_{m \to \infty} (m + 1)\,\|(m + 1)\alpha\| \le 1 / \sqrt{5}$. -/
theorem liminf_mul_distInt_le_one_div_sqrt_five (α : ℝ) :
    liminf (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * α)) atTop ≤
      1 / Real.sqrt 5 := by
  rw [← TauCeti.markovConstant_def]
  exact TauCeti.markovConstant_le_one_div_sqrt_five α

/-- **Exact Hurwitz--Markov tail constant at the golden ratio**:
$\liminf_{m \to \infty} (m + 1)\,\|(m + 1)\varphi\| = 1 / \sqrt{5}$. -/
theorem liminf_mul_distInt_goldenRatio :
    liminf
        (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * Real.distInt ((m + 1 : ℕ) * Real.goldenRatio))
        atTop =
      1 / Real.sqrt 5 := by
  rw [← TauCeti.markovConstant_def]
  exact TauCeti.markovConstant_goldenRatio

/-- **Repaired tail separation bound for `kroneckerPointSet2D Real.goldenRatio n`**: for all
$M \ge 1$, $n \ge 1$, and indices $k, l \in \mathbb{N}$ with $M \le |l - k|$, the corresponding
golden-ratio Kronecker points have `hyperbolicDist` at least $(1 / (\sqrt{5} + 1 / (2M))) / n$. -/
theorem kroneckerPoint2D_goldenRatio_tail_hyperbolicDist_ge {M n k l : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hsep : (M : ℤ) ≤ |(l : ℤ) - k|) :
    (1 / (Real.sqrt 5 + 1 / (2 * (M : ℝ)))) / (n : ℝ) ≤
      hyperbolicDist ![(k : ℝ) / n, Int.fract (k * Real.goldenRatio)]
        ![(l : ℝ) / n, Int.fract (l * Real.goldenRatio)] := by
  set q : ℕ := ((l : ℤ) - k).natAbs
  have hMq : M ≤ q := Int.ofNat_le.mp (by simpa only [q, Int.natCast_natAbs] using hsep)
  have hq1 : 1 ≤ q := hM.trans hMq
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hMqR : (M : ℝ) ≤ q := by exact_mod_cast hMq
  have hsqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hmono : 1 / (Real.sqrt 5 + 1 / (2 * (M : ℝ))) ≤
      1 / (Real.sqrt 5 + 1 / (2 * (q : ℝ))) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hdiv : 1 / (2 * (q : ℝ)) ≤ 1 / (2 * (M : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hgold : 1 / (Real.sqrt 5 + 1 / (2 * (q : ℝ))) ≤
      (q : ℝ) * Real.distInt ((q : ℝ) * Real.goldenRatio) :=
    Real.one_div_sqrt_five_add_one_div_two_mul_le_mul_distInt_goldenRatio hq1
  exact (div_le_div_of_nonneg_right (hmono.trans hgold) (Nat.cast_nonneg n)).trans
    (kroneckerPoint2D_hyperbolicDist_ge hn)

/-- Membership-equipped form of `kroneckerPoint2D_goldenRatio_tail_hyperbolicDist_ge` for
$k, l \in \{1, \dots, n\}$ with $M \le |l - k|$ ($M \ge 1$, $n \ge 1$). -/
theorem mem_kroneckerPointSet2D_goldenRatio_and_tail_hyperbolicDist_ge {M n k l : ℕ}
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hk : k ∈ Finset.Icc 1 n) (hl : l ∈ Finset.Icc 1 n)
    (hsep : (M : ℤ) ≤ |(l : ℤ) - k|) :
    ![(k : ℝ) / n, Int.fract (k * Real.goldenRatio)] ∈ kroneckerPointSet2D Real.goldenRatio n ∧
      ![(l : ℝ) / n, Int.fract (l * Real.goldenRatio)] ∈ kroneckerPointSet2D Real.goldenRatio n ∧
      ![(k : ℝ) / n, Int.fract (k * Real.goldenRatio)] ≠
        ![(l : ℝ) / n, Int.fract (l * Real.goldenRatio)] ∧
      (1 / (Real.sqrt 5 + 1 / (2 * (M : ℝ)))) / (n : ℝ) ≤
        hyperbolicDist ![(k : ℝ) / n, Int.fract (k * Real.goldenRatio)]
          ![(l : ℝ) / n, Int.fract (l * Real.goldenRatio)] := by
  refine ⟨mem_kroneckerPointSet2D_iff.mpr ⟨k, hk, rfl⟩,
    mem_kroneckerPointSet2D_iff.mpr ⟨l, hl, rfl⟩, fun heq ↦ ?_,
    kroneckerPoint2D_goldenRatio_tail_hyperbolicDist_ge hM hn hsep⟩
  rw [cons_div_eq_imp hn heq, sub_self, abs_zero] at hsep
  omega

/-- As $M \to \infty$, the golden-ratio tail constant $1 / (\sqrt{5} + 1 / (2M))$ tends to
$1 / \sqrt{5}$. -/
theorem tendsto_goldenRatio_tailConstant :
    Tendsto (fun M : ℕ ↦ 1 / (Real.sqrt 5 + 1 / (2 * (M : ℝ)))) atTop
      (nhds (1 / Real.sqrt 5)) := by
  have hsqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hdiv : Tendsto (fun M : ℕ ↦ 1 / (2 * (M : ℝ))) atTop (nhds 0) := by
    have hlin : Tendsto (fun M : ℕ ↦ 2 * (M : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hlin
  have hden : Tendsto (fun M : ℕ ↦ Real.sqrt 5 + 1 / (2 * (M : ℝ))) atTop
      (nhds (Real.sqrt 5)) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv
  exact tendsto_const_nhds.div hden hsqrt5_pos.ne'

/-! ### Exact global golden-ratio constant `(3 - √5) / 2` and universal `2 / 5` barrier -/

private lemma sqrt_five_bounds : (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma fract_one_mul_goldenRatio :
    Int.fract ((1 : ℝ) * Real.goldenRatio) = (Real.sqrt 5 - 1) / 2 := by
  obtain ⟨h2, h3⟩ := sqrt_five_bounds
  rw [one_mul, Int.fract_eq_iff]
  exact ⟨by linarith, by linarith, 1, by rw [Real.goldenRatio]; push_cast; ring⟩

private lemma fract_two_mul_goldenRatio :
    Int.fract ((2 : ℝ) * Real.goldenRatio) = Real.sqrt 5 - 2 := by
  obtain ⟨h2, h3⟩ := sqrt_five_bounds
  rw [Int.fract_eq_iff]
  exact ⟨by linarith, by linarith, 3, by rw [Real.goldenRatio]; push_cast; ring⟩

private lemma distInt_goldenRatio :
    Real.distInt Real.goldenRatio = (3 - Real.sqrt 5) / 2 := by
  obtain ⟨h2, h3⟩ := sqrt_five_bounds
  refine le_antisymm ?_ ?_
  · calc Real.distInt Real.goldenRatio
        ≤ |Real.goldenRatio - (2 : ℤ)| := Real.distInt_le_abs_sub_int _ 2
      _ = |-(3 - Real.sqrt 5) / 2| := by rw [Real.goldenRatio]; push_cast; ring_nf
      _ = (3 - Real.sqrt 5) / 2 := by rw [neg_div, abs_neg, abs_of_pos (by linarith)]
  · rw [Real.distInt_def]
    set z : ℤ := round Real.goldenRatio
    rcases le_or_gt z 1 with hz | hz
    · have hzR : (z : ℝ) ≤ 1 := by exact_mod_cast hz
      have hpos : 0 ≤ Real.goldenRatio - z := by rw [Real.goldenRatio]; linarith
      rw [abs_of_nonneg hpos, Real.goldenRatio]
      linarith
    · have hzR : (2 : ℝ) ≤ z := by exact_mod_cast (by omega : 2 ≤ z)
      have hle : (3 - Real.sqrt 5) / 2 ≤ z - Real.goldenRatio := by
        rw [Real.goldenRatio]; linarith
      exact hle.trans (by rw [abs_sub_comm]; exact le_abs_self _)

/-- Strict inequality $(3 - \sqrt{5}) / 2 < 1 / \sqrt{5}$ comparing the global golden-ratio
Kronecker constant against Hurwitz's constant $1 / \sqrt{5}$. -/
theorem three_sub_sqrt_five_div_two_lt_one_div_sqrt_five :
    (3 - Real.sqrt 5) / 2 < 1 / Real.sqrt 5 := by
  have hsqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h3sqrt5 : 3 * Real.sqrt 5 < 7 := by nlinarith [sq_nonneg (7 - 3 * Real.sqrt 5)]
  rw [div_lt_div_iff₀ (by norm_num) hsqrt5_pos]
  nlinarith

/-- **Exact upper attainment at the golden ratio**: for every $n \ge 2$, the points $k = 1$ and
$k = 2$ in `kroneckerPointSet2D Real.goldenRatio n` are distinct and have `hyperbolicDist` equal
to $((3 - \sqrt{5}) / 2) / n$. -/
theorem exists_mem_kroneckerPointSet2D_goldenRatio_hyperbolicDist_eq {n : ℕ} (hn : 2 ≤ n) :
    ∃ x ∈ kroneckerPointSet2D Real.goldenRatio n,
      ∃ y ∈ kroneckerPointSet2D Real.goldenRatio n,
        x ≠ y ∧ hyperbolicDist x y = ((3 - Real.sqrt 5) / 2) / (n : ℝ) := by
  obtain ⟨_, h3⟩ := sqrt_five_bounds
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let x : Fin 2 → ℝ := ![((1 : ℕ) : ℝ) / n, Int.fract ((1 : ℕ) * Real.goldenRatio)]
  let y : Fin 2 → ℝ := ![((2 : ℕ) : ℝ) / n, Int.fract ((2 : ℕ) * Real.goldenRatio)]
  have hx : x ∈ kroneckerPointSet2D Real.goldenRatio n :=
    mem_kroneckerPointSet2D_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hy : y ∈ kroneckerPointSet2D Real.goldenRatio n :=
    mem_kroneckerPointSet2D_iff.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩, rfl⟩
  have hxy : x ≠ y := fun heq ↦ by
    have := cons_div_eq_imp (by omega : 0 < n) heq
    omega
  refine ⟨x, hx, y, hy, hxy, ?_⟩
  rw [hyperbolicDist_fin_two]
  simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
    fract_one_mul_goldenRatio, fract_two_mul_goldenRatio]
  have hsub1 : (1 : ℝ) / n - (2 : ℝ) / n = -(1 / (n : ℝ)) := by ring
  have hsub2 : (Real.sqrt 5 - 1) / 2 - (Real.sqrt 5 - 2) = (3 - Real.sqrt 5) / 2 := by ring
  rw [hsub1, hsub2, neg_mul, abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hnR),
    abs_of_pos (by linarith)]
  ring

/-- **Sharp global lower bound for `kroneckerPointSet2D Real.goldenRatio n`**: for all $n \ge 1$ and
distinct $x, y \in X_n(\varphi)$, $((3 - \sqrt{5}) / 2) / n \le \mathrm{hyperbolicDist}(x, y)$. -/
theorem kroneckerPointSet2D_goldenRatio_hyperbolicDist_ge {n : ℕ} (hn : 1 ≤ n)
    {x y : Fin 2 → ℝ} (hx : x ∈ kroneckerPointSet2D Real.goldenRatio n)
    (hy : y ∈ kroneckerPointSet2D Real.goldenRatio n) (hxy : x ≠ y) :
    ((3 - Real.sqrt 5) / 2) / (n : ℝ) ≤ hyperbolicDist x y := by
  obtain ⟨k, _, rfl⟩ := mem_kroneckerPointSet2D_iff.mp hx
  obtain ⟨l, _, rfl⟩ := mem_kroneckerPointSet2D_iff.mp hy
  set m : ℕ := ((l : ℤ) - k).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr fun h0 ↦ hxy (by
    have hkl : k = l := by omega
    rw [hkl])
  have hm_bound :
      (3 - Real.sqrt 5) / 2 ≤ (m : ℝ) * Real.distInt ((m : ℝ) * Real.goldenRatio) := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_pos) with hm1 | hm2
    · rw [← hm1, Nat.cast_one, one_mul, one_mul, distInt_goldenRatio]
    · have hmR_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast (hm2 : 2 ≤ m)
      have hsqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
      have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      have h11 : 11 * Real.sqrt 5 ≤ 25 := by nlinarith [sq_nonneg (25 - 11 * Real.sqrt 5)]
      have hgold : 1 / (Real.sqrt 5 + 1 / (2 * (m : ℝ))) ≤
          (m : ℝ) * Real.distInt ((m : ℝ) * Real.goldenRatio) :=
        Real.one_div_sqrt_five_add_one_div_two_mul_le_mul_distInt_goldenRatio hm_pos
      have hq4 : 1 / (Real.sqrt 5 + 1 / 4) ≤ 1 / (Real.sqrt 5 + 1 / (2 * (m : ℝ))) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hdiv : 1 / (2 * (m : ℝ)) ≤ 1 / 4 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      refine le_trans ?_ (hq4.trans hgold)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
  exact (div_le_div_of_nonneg_right hm_bound (Nat.cast_nonneg n)).trans
    (kroneckerPoint2D_hyperbolicDist_ge hn)

/-- The golden-ratio Kronecker construction makes $(3 - \sqrt{5}) / 2$ globally admissible in
dimension $2$. -/
theorem isGowersAdmissible_two_three_sub_sqrt_five_div_two :
    IsGowersAdmissible 2 ((3 - Real.sqrt 5) / 2) := by
  obtain ⟨_, h3⟩ := sqrt_five_bounds
  exact ⟨by linarith, fun n hn ↦ ⟨kroneckerPointSet2D Real.goldenRatio n,
    card_kroneckerPointSet2D hn, kroneckerPointSet2D_subset_unitCube hn,
    fun _ hx _ hy hxy ↦ kroneckerPointSet2D_goldenRatio_hyperbolicDist_ge hn hx hy hxy⟩⟩

/-- No constant $c > (3 - \sqrt{5}) / 2$ (in particular $c = 1 / \sqrt{5}$) separates all distinct
pairs in `kroneckerPointSet2D Real.goldenRatio n` for any $n \ge 2$. -/
theorem not_kroneckerPointSet2D_goldenRatio_separated_of_gt {c : ℝ}
    (hc : (3 - Real.sqrt 5) / 2 < c) {n : ℕ} (hn : 2 ≤ n) :
    ¬∀ x ∈ kroneckerPointSet2D Real.goldenRatio n,
      ∀ y ∈ kroneckerPointSet2D Real.goldenRatio n, x ≠ y →
        c / (n : ℝ) ≤ hyperbolicDist x y := by
  intro hsep
  obtain ⟨x, hx, y, hy, hxy, heq⟩ :=
    exists_mem_kroneckerPointSet2D_goldenRatio_hyperbolicDist_eq hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact (div_lt_div_of_pos_right hc hnR).not_ge (heq ▸ hsep x hx y hy hxy)

/-- Strict inequality $2 / 5 < 1 / \sqrt{5}$ comparing the universal $3$-point Kronecker barrier
$2 / 5$ against Hurwitz's constant $1 / \sqrt{5}$. -/
theorem two_div_five_lt_one_div_sqrt_five : (2 / 5 : ℝ) < 1 / Real.sqrt 5 := by
  have hsqrt5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2sqrt5 : 2 * Real.sqrt 5 < 5 := by nlinarith [sq_nonneg (5 - 2 * Real.sqrt 5)]
  rw [div_lt_div_iff₀ (by norm_num) hsqrt5_pos]
  linarith

private lemma fract_nat_mul_eq_fract_nat_mul_fract (k : ℕ) (α : ℝ) :
    Int.fract ((k : ℝ) * α) = Int.fract ((k : ℝ) * Int.fract α) := by
  have hsplit : (k : ℝ) * α = (k : ℝ) * Int.fract α + ((k * ⌊α⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [hsplit, Int.fract_add_intCast]

/-- **Universal $2 / 5$ upper barrier for `kroneckerPointSet2D`**: for *every* real slope
$\alpha \in \mathbb{R}$ and *every* $n \ge 3$, there exist distinct points
$x, y \in X_n(\alpha)$ with $\mathrm{hyperbolicDist}(x, y) \le (2 / 5) / n$. -/
theorem exists_mem_kroneckerPointSet2D_hyperbolicDist_le_two_div_five (α : ℝ) {n : ℕ}
    (hn : 3 ≤ n) :
    ∃ x ∈ kroneckerPointSet2D α n, ∃ y ∈ kroneckerPointSet2D α n,
      x ≠ y ∧ hyperbolicDist x y ≤ (2 / 5 : ℝ) / (n : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set u : ℝ := Int.fract α
  have hu0 : 0 ≤ u := Int.fract_nonneg α
  have hu1 : u < 1 := Int.fract_lt_one α
  let p₁ : Fin 2 → ℝ := ![((1 : ℕ) : ℝ) / n, Int.fract ((1 : ℕ) * α)]
  let p₂ : Fin 2 → ℝ := ![((2 : ℕ) : ℝ) / n, Int.fract ((2 : ℕ) * α)]
  let p₃ : Fin 2 → ℝ := ![((3 : ℕ) : ℝ) / n, Int.fract ((3 : ℕ) * α)]
  have hp₁ : p₁ ∈ kroneckerPointSet2D α n :=
    mem_kroneckerPointSet2D_iff.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hp₂ : p₂ ∈ kroneckerPointSet2D α n :=
    mem_kroneckerPointSet2D_iff.mpr ⟨2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hp₃ : p₃ ∈ kroneckerPointSet2D α n :=
    mem_kroneckerPointSet2D_iff.mpr ⟨3, Finset.mem_Icc.mpr ⟨by omega, hn⟩, rfl⟩
  have h12_ne : p₁ ≠ p₂ := fun heq ↦ absurd (cons_div_eq_imp (by omega : 0 < n) heq) (by decide)
  have h13_ne : p₁ ≠ p₃ := fun heq ↦ absurd (cons_div_eq_imp (by omega : 0 < n) heq) (by decide)
  have hf1 : Int.fract ((1 : ℝ) * α) = u := by simp [u]
  rcases le_or_gt u (2 / 5) with hu_lo | hu_gt
  · refine ⟨p₁, hp₁, p₂, hp₂, h12_ne, ?_⟩
    have hf2 : Int.fract ((2 : ℝ) * α) = 2 * u := by
      simpa only [Nat.cast_ofNat] using (fract_nat_mul_eq_fract_nat_mul_fract 2 α).trans
        (Int.fract_eq_iff.mpr ⟨by linarith, by linarith, 0, by simp [u]⟩)
    rw [hyperbolicDist_fin_two]
    simp only [p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
      hf1, hf2]
    rw [show (1 : ℝ) / n - (2 : ℝ) / n = -(1 / (n : ℝ)) by ring, abs_mul, abs_neg,
      abs_of_pos (one_div_pos.mpr hnR), show u - 2 * u = -u by ring, abs_neg, abs_of_nonneg hu0]
    calc (1 / (n : ℝ)) * u ≤ (1 / (n : ℝ)) * (2 / 5) :=
          mul_le_mul_of_nonneg_left hu_lo (by positivity)
      _ = (2 / 5 : ℝ) / n := by ring
  · rcases lt_or_ge u (3 / 5) with hu_mid | hu_hi
    · refine ⟨p₁, hp₁, p₃, hp₃, h13_ne, ?_⟩
      have hf3 : Int.fract ((3 : ℝ) * α) = 3 * u - 1 := by
        simpa only [Nat.cast_ofNat] using (fract_nat_mul_eq_fract_nat_mul_fract 3 α).trans
          (Int.fract_eq_iff.mpr ⟨by linarith, by linarith, 1, by
            change (3 : ℝ) * u - (3 * u - 1) = (1 : ℤ)
            push_cast; ring⟩)
      rw [hyperbolicDist_fin_two]
      simp only [p₁, p₃, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
        hf1, hf3]
      have habs : |u - (3 * u - 1)| ≤ 1 / 5 := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [show (1 : ℝ) / n - (3 : ℝ) / n = -(2 / (n : ℝ)) by ring, abs_mul, abs_neg,
        abs_of_pos (by positivity)]
      calc (2 / (n : ℝ)) * |u - (3 * u - 1)|
          ≤ (2 / (n : ℝ)) * (1 / 5) := mul_le_mul_of_nonneg_left habs (by positivity)
        _ = (2 / 5 : ℝ) / n := by ring
    · refine ⟨p₁, hp₁, p₂, hp₂, h12_ne, ?_⟩
      have hf2 : Int.fract ((2 : ℝ) * α) = 2 * u - 1 := by
        simpa only [Nat.cast_ofNat] using (fract_nat_mul_eq_fract_nat_mul_fract 2 α).trans
          (Int.fract_eq_iff.mpr ⟨by linarith, by linarith, 1, by
            change (2 : ℝ) * u - (2 * u - 1) = (1 : ℤ)
            push_cast; ring⟩)
      rw [hyperbolicDist_fin_two]
      simp only [p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_ofNat,
        hf1, hf2]
      rw [show (1 : ℝ) / n - (2 : ℝ) / n = -(1 / (n : ℝ)) by ring, abs_mul, abs_neg,
        abs_of_pos (one_div_pos.mpr hnR), abs_of_nonneg (by linarith : 0 ≤ u - (2 * u - 1))]
      calc (1 / (n : ℝ)) * (u - (2 * u - 1))
          ≤ (1 / (n : ℝ)) * (2 / 5) :=
            mul_le_mul_of_nonneg_left (by linarith : u - (2 * u - 1) ≤ 2 / 5) (by positivity)
        _ = (2 / 5 : ℝ) / n := by ring

/-- For every slope $\alpha \in \mathbb{R}$, every constant $c > 2 / 5$ (in particular
$c = 1 / \sqrt{5}$), and every $n \ge 3$, `kroneckerPointSet2D α n` fails to be
$(c / n)$-separated in `hyperbolicDist`. -/
theorem not_kroneckerPointSet2D_separated_of_two_div_five_lt (α : ℝ) {c : ℝ}
    (hc : 2 / 5 < c) {n : ℕ} (hn : 3 ≤ n) :
    ¬∀ x ∈ kroneckerPointSet2D α n, ∀ y ∈ kroneckerPointSet2D α n, x ≠ y →
      c / (n : ℝ) ≤ hyperbolicDist x y := by
  intro hsep
  obtain ⟨x, hx, y, hy, hxy, hle⟩ :=
    exists_mem_kroneckerPointSet2D_hyperbolicDist_le_two_div_five α hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  exact (hle.trans_lt (div_lt_div_of_pos_right hc hnR)).not_ge (hsep x hx y hy hxy)

end Papers.arxiv_2607_27780
