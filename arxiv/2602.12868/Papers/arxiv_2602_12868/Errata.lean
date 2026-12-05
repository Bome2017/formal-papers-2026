module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomasz Kobos and Marin Varivoda, "A Complex Analogue of Spencer's Six Standard Deviations Theorem
and the Complex Banach--Mazur Distance", arXiv:2602.12868 (v1), https://arxiv.org/abs/2602.12868.
Original paper copyright (c) 2026 Tomasz Kobos and Marin Varivoda, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_12868/README.md. -/

public import PaperLib.Analysis.BanachLocalTheory.ComplexLpDistance
public import Papers.arxiv_2602_12868.ToricBodies

/-!
# Source Discrepancies and Repaired Statements (`arXiv:2602.12868v1`)

Formal counterexamples (on canonical carriers satisfying all standing assumptions of the paper)
and sharp repaired theorems for the four compiled statement / proof-step discrepancies identified
in `PaperArxiv.tex` (`arXiv:2602.12868v1`):

1. **Section 3 prose (`line 254`)**: the inline bound
   $\|A(e_i)\|_2 \le \sqrt{n}\|A(e_i)\|_\infty \le 1$ omits $\sqrt{n}$ on the right-hand side;
   the tight upper bound is $\sqrt{n}$ (as used in Hadamard's determinant bound
   $|\det A| \le n^{n/2}$).
2. **Section 4 remark after Lemma 4.3 (`line 504`)**: the remark names
   $(k, l) = (1, 1)$ instead of $(0, 0)$ as the unique grid point that lies in $B(v)$ iff
   $b > 0$.
3. **Section 4, Class 4 Type 2 proof (`lines 743–747`)**: on the branch $x, y, z \ge 0$ and
   $w \in (-1/2, 1/2)$, inequality 3 ($4z^2 - 4bwz + b^2 > 3$) implies
   $z > (-b + \sqrt{3(4 - b^2)})/4 \ge 1/2$, not $-z > (-b + \sqrt{3(4 - b^2)})/4 \ge 1/2$.
4. **Section 4, Class 4 Type 1 proof (`line 786`)**: $\cos \psi$ and $\cos(\psi - 2\pi/3)$ can
   both lie in the closed interval $[-1/2, 1/2]$ (e.g. at $\psi = \pi/3$); the obstruction holds
   for the open interval $(-1/2, 1/2)$, which matches the hypotheses of Lemma 4.6.

## Main declarations

- **Erratum 1 (`line 254`)**: `Papers.arxiv_2602_12868.erratum_line254_counterexample_id`,
  `Papers.arxiv_2602_12868.erratum_line254_counterexample_hadamard`,
  `Papers.arxiv_2602_12868.erratum_line254_repaired`.
- **Erratum 2 (`line 504`)**: `Papers.arxiv_2602_12868.erratum_line504_counterexample`,
  `Papers.arxiv_2602_12868.erratum_line504_counterexample_half`,
  `Papers.arxiv_2602_12868.erratum_line504_repaired`.
- **Erratum 3 (`lines 743–747`)**: `Papers.arxiv_2602_12868.erratum_lines743_747_counterexample`,
  `Papers.arxiv_2602_12868.erratum_lines743_747_repaired`,
  `Papers.arxiv_2602_12868.erratum_lines743_747_branch_repaired`.
- **Erratum 4 (`line 786`)**: `Papers.arxiv_2602_12868.erratum_line786_counterexample`,
  `Papers.arxiv_2602_12868.erratum_line786_repaired`.

## Source correspondence

- `PaperArxiv.tex` (`arXiv:2602.12868v1`), Section 3 (`line 254`):
  `erratum_line254_counterexample_id`, `erratum_line254_counterexample_hadamard`,
  `erratum_line254_repaired`.
- `PaperArxiv.tex` (`arXiv:2602.12868v1`), Section 4 (`line 504`, remark after
  Lemma 4.3): `erratum_line504_counterexample`,
  `erratum_line504_counterexample_half`, `erratum_line504_repaired`.
- `PaperArxiv.tex` (`arXiv:2602.12868v1`), Section 4 (`lines 743–747`, Class 4 Type 2):
  `erratum_lines743_747_counterexample`, `erratum_lines743_747_repaired`,
  `erratum_lines743_747_branch_repaired`.
- `PaperArxiv.tex` (`arXiv:2602.12868v1`), Section 4 (`line 786`, Class 4 Type 1):
  `erratum_line786_counterexample`, `erratum_line786_repaired`.
-/

namespace Papers.arxiv_2602_12868

@[expose] public section

/-! ### Erratum 1: Section 3 (`line 254`) Column-Norm Bound -/

private lemma one_lt_sqrt_nat {n : ℕ} (hn : 2 ≤ n) : 1 < √(n : ℝ) := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  rw [Real.lt_sqrt zero_le_one, one_pow]
  exact hn1

private lemma norm_toLp_one_top_col {n : ℕ} (j : Fin n) :
    ‖WithLp.toLp ⊤ (fun i ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun i ↦ ?_) zero_le_one
    rw [PiLp.toLp_apply, Matrix.one_apply]
    split_ifs <;> simp
  · calc (1 : ℝ) = ‖(WithLp.toLp ⊤ fun i ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j) j‖ := by
          rw [PiLp.toLp_apply, Matrix.one_apply_eq, norm_one]
      _ ≤ ‖WithLp.toLp ⊤ fun i ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i j‖ :=
          PiLp.norm_apply_le _ j

/-- Counterexample to the right-hand inequality $\sqrt{n}\|A(e_i)\|_\infty \le 1$ in Section 3
(`line 254`): for every $n \ge 2$, the identity matrix $A = I_n$ satisfies
$\|A\|_{1 \to \infty} \le 1$, yet $\sqrt{n}\|A(e_0)\|_\infty = \sqrt{n} > 1$. -/
theorem erratum_line254_counterexample_id {n : ℕ} (hn : 2 ≤ n) :
    ‖Matrix.piLpCLM ℂ 1 ⊤ (1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 ∧
      ¬ (√(n : ℝ) *
        ‖WithLp.toLp ⊤ (fun i ↦ (1 : Matrix (Fin n) (Fin n) ℂ) i ⟨0, by omega⟩)‖ ≤ 1) := by
  refine ⟨?_, ?_⟩
  · refine Matrix.opNorm_piLpCLM_one_top_le _ zero_le_one fun i j ↦ ?_
    rw [Matrix.one_apply]
    split_ifs <;> simp
  · rw [norm_toLp_one_top_col ⟨0, by omega⟩, mul_one]
    exact not_le_of_gt (one_lt_sqrt_nat hn)

/-- Counterexample to the chained Euclidean bound $\|A(e_i)\|_2 \le 1$ in Section 3 (`line 254`):
for every $n \ge 2$, the unnormalized DFT Hadamard matrix $H = F_n$ satisfies
$\|H\|_{1 \to \infty} \le 1$, yet $\|H(e_0)\|_2 = \sqrt{n} > 1$. -/
theorem erratum_line254_counterexample_hadamard {n : ℕ} (hn : 2 ≤ n) :
    ‖Matrix.piLpCLM ℂ 1 ⊤ (Matrix.dftHadamardMatrix n)‖ ≤ 1 ∧
      ‖WithLp.toLp 2 (fun i ↦ Matrix.dftHadamardMatrix n i ⟨0, by omega⟩)‖ = √(n : ℝ) ∧
      ¬ (‖WithLp.toLp 2 (fun i ↦ Matrix.dftHadamardMatrix n i ⟨0, by omega⟩)‖ ≤ 1) := by
  have hH := Matrix.isHadamard_dftHadamardMatrix n (by omega)
  have hentry (i j : Fin n) : ‖Matrix.dftHadamardMatrix n i j‖ = 1 := by
    have hmem := hH.apply_mem i j
    have hsq : ‖Matrix.dftHadamardMatrix n i j‖ * ‖Matrix.dftHadamardMatrix n i j‖ = 1 := by
      nth_rw 1 [← norm_star (Matrix.dftHadamardMatrix n i j)]
      rw [← norm_mul, mul_comm, Unitary.mul_star_self_of_mem hmem, norm_one]
    nlinarith [norm_nonneg (Matrix.dftHadamardMatrix n i j)]
  have hop : ‖Matrix.piLpCLM ℂ 1 ⊤ (Matrix.dftHadamardMatrix n)‖ ≤ 1 :=
    Matrix.opNorm_piLpCLM_one_top_le _ zero_le_one fun i j ↦ (hentry i j).le
  have hnorm :
      ‖WithLp.toLp 2 (fun i ↦ Matrix.dftHadamardMatrix n i ⟨0, by omega⟩)‖ = √(n : ℝ) := by
    rw [PiLp.norm_eq_of_L2]
    simp only [hentry, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨hop, hnorm, ?_⟩
  rw [hnorm]
  exact not_le_of_gt (one_lt_sqrt_nat hn)

/-- Repaired column-norm bound for Section 3 (`line 254`): for every $n \ge 1$, every
$n \times n$ complex matrix $A$ with $\|A\|_{1 \to \infty} \le 1$, and every column $j$,
$\|A(e_j)\|_2 \le \sqrt{n}\|A(e_j)\|_\infty \le \sqrt{n}$. -/
theorem erratum_line254_repaired {n : ℕ} (hn : 1 ≤ n) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ‖Matrix.piLpCLM ℂ 1 ⊤ A‖ ≤ 1) (j : Fin n) :
    ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ≤ √(n : ℝ) * ‖WithLp.toLp ⊤ (fun i ↦ A i j)‖ ∧
      √(n : ℝ) * ‖WithLp.toLp ⊤ (fun i ↦ A i j)‖ ≤ √(n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hsqrt_nonneg : 0 ≤ √(n : ℝ) := (Real.sqrt_pos.2 hn_pos).le
  have h2_le :
      ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ≤ √(n : ℝ) * ‖WithLp.toLp ⊤ (fun i ↦ A i j)‖ := by
    have hsq :
        ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 ≤
          (√(n : ℝ) * ‖WithLp.toLp ⊤ (fun i ↦ A i j)‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt hn_pos.le]
      calc ∑ i : Fin n, ‖WithLp.toLp 2 (fun i ↦ A i j) i‖ ^ 2
          = ∑ i : Fin n, ‖WithLp.toLp ⊤ (fun i ↦ A i j) i‖ ^ 2 := by rfl
        _ ≤ ∑ _i : Fin n, ‖WithLp.toLp ⊤ (fun i ↦ A i j)‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2
        _ = (n : ℝ) * ‖WithLp.toLp ⊤ (fun i ↦ A i j)‖ ^ 2 := by simp
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have htop_le : ‖WithLp.toLp ⊤ (fun i ↦ A i j)‖ ≤ 1 := by
    let ej : PiLp 1 (fun _ : Fin n ↦ ℂ) := PiLp.single 1 j 1
    have hej : ‖ej‖ = 1 := by simp [ej]
    have hcol_eq : Matrix.piLpCLM ℂ 1 ⊤ A ej = WithLp.toLp ⊤ (fun i ↦ A i j) := by
      ext i
      simp [Matrix.piLpCLM_apply, ej]
    calc ‖WithLp.toLp ⊤ (fun i ↦ A i j)‖
        = ‖Matrix.piLpCLM ℂ 1 ⊤ A ej‖ := by rw [hcol_eq]
      _ ≤ ‖Matrix.piLpCLM ℂ 1 ⊤ A‖ * ‖ej‖ := (Matrix.piLpCLM ℂ 1 ⊤ A).le_opNorm ej
      _ ≤ 1 * 1 := mul_le_mul hA hej.le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨h2_le, mul_le_of_le_one_right hsqrt_nonneg htop_le⟩

/-! ### Erratum 2: Section 4 (`line 504`) Grid-Point Membership Remark -/

/-- Counterexample to the remark after grid placement (`line 504`): for every $b \in [0, 1]$,
neither $(1, 1)$ nor its shifted counterpart $(2, 1)$ (under $-k \mapsto k$) belongs to the open
toric body centered at
$(b, \mathrm{gridPlacementPhase}(b), \overline{\mathrm{gridPlacementPhase}(b)})$. -/
theorem erratum_line504_counterexample {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    gridPoint (1, 1) ∉
        toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)] ∧
      gridPoint (2, 1) ∉
        toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)] :=
  ⟨gridPoint_one_one_notMem_toricBody_gridPlacement hb,
    gridPoint_ne_zero_notMem_toricBody_gridPlacement hb (by decide)⟩

/-- Explicit counterexample at $b = 1 / 2 > 0$ refuting the equivalence claiming that
$(1, 1)$ (or shifted $(2, 1)$) belongs to the grid-placement toric body iff $b > 0$. -/
theorem erratum_line504_counterexample_half :
    (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (0 : ℝ) < 1 / 2 ∧
      gridPoint (1, 1) ∉
        toricBody ![((1 / 2 : ℝ) : ℂ), gridPlacementPhase (1 / 2),
          star (gridPlacementPhase (1 / 2))] ∧
      gridPoint (2, 1) ∉
        toricBody ![((1 / 2 : ℝ) : ℂ), gridPlacementPhase (1 / 2),
          star (gridPlacementPhase (1 / 2))] ∧
      ¬ (∀ b ∈ Set.Icc (0 : ℝ) 1,
        gridPoint (1, 1) ∈
            toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)] ↔ 0 < b) := by
  have hb : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hnot := erratum_line504_counterexample hb
  refine ⟨hb, by norm_num, hnot.1, hnot.2, ?_⟩
  intro hall
  exact hnot.1 ((hall (1 / 2) hb).mpr (by norm_num))

/-- Repaired remark for `line 504`: for $b \in [0, 1]$, the grid point $(0, 0)$ lies in
$B(b, \mathrm{gridPlacementPhase}(b), \overline{\mathrm{gridPlacementPhase}(b)})$ iff $b > 0$,
and when $b = 0$ the open toric body is disjoint from the $9$-point grid. -/
theorem erratum_line504_repaired {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (gridPoint (0, 0) ∈
        toricBody ![(b : ℂ), gridPlacementPhase b, star (gridPlacementPhase b)] ↔ 0 < b) ∧
      Disjoint toricGrid
        (toricBody ![(0 : ℂ), gridPlacementPhase 0, star (gridPlacementPhase 0)]) :=
  ⟨gridPoint_zero_mem_toricBody_gridPlacement_iff hb,
    toricGrid_disjoint_toricBody_gridPlacement_zero⟩

/-! ### Erratum 3: Section 4 (`lines 743–747`) Class 4 Type 2 Sign Discrepancy -/

private lemma cos_pi_sub_pi_div_three : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]

private lemma sin_pi_sub_pi_div_three : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
  rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

/-- Explicit counterexample to the $-z > (-b + \sqrt{3(4 - b^2)})/4 \ge 1/2$ deduction in
Section 4 (`lines 743–747`): at $b = 1$, $\gamma = -\pi/4$, $\psi = -13\pi/12$, all standing and
branch hypotheses hold, yet $-z < 0$ and $-z$ is strictly below both $(-b + \sqrt{3(4 - b^2)})/4$
and $1/2$. -/
theorem erratum_lines743_747_counterexample :
    let b : ℝ := 1
    let γ : ℝ := -Real.pi / 4
    let ψ : ℝ := -13 * Real.pi / 12
    let x : ℝ := Real.cos γ
    let y : ℝ := Real.cos (γ + 2 * Real.pi / 3)
    let z : ℝ := Real.cos (γ + Real.pi / 3)
    let w : ℝ := Real.cos (ψ + 2 * Real.pi / 3)
    let t : ℝ := Real.cos (ψ + 4 * Real.pi / 3)
    b ∈ Set.Icc (0 : ℝ) 1 ∧
      0 ≤ x ∧ 0 ≤ y ∧ 0 < y ∧ 0 ≤ z ∧ 0 < z ∧
      w ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧ 1 / 2 < t ∧
      3 < 4 * x ^ 2 + 4 * b * w * x + b ^ 2 ∧
      3 < 4 * x ^ 2 + 4 * b * t * x + b ^ 2 ∧
      3 < 4 * z ^ 2 - 4 * b * w * z + b ^ 2 ∧
      -z < 0 ∧ ¬ ((-b + √(3 * (4 - b ^ 2))) / 4 < -z) ∧ ¬ (1 / 2 < -z) := by
  dsimp only
  have hs2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1s2 : 1 < √2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1s3 : 1 < √3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hx_eq : Real.cos (-Real.pi / 4) = √2 / 2 := by
    rw [show (-Real.pi / 4 : ℝ) = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
  have hy_eq : Real.cos (-Real.pi / 4 + 2 * Real.pi / 3) = (√3 - 1) * √2 / 4 := by
    rw [show (-Real.pi / 4 + 2 * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 - Real.pi / 4 by ring,
      Real.cos_sub, cos_pi_sub_pi_div_three, sin_pi_sub_pi_div_three, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    ring
  have hz_eq : Real.cos (-Real.pi / 4 + Real.pi / 3) = (√3 + 1) * √2 / 4 := by
    rw [show (-Real.pi / 4 + Real.pi / 3 : ℝ) = Real.pi / 3 - Real.pi / 4 by ring,
      Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    ring
  have hw_eq : Real.cos (-13 * Real.pi / 12 + 2 * Real.pi / 3) = (√3 - 1) * √2 / 4 := by
    rw [show (-13 * Real.pi / 12 + 2 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3 - Real.pi / 4) by ring,
      Real.cos_neg, Real.cos_sub, cos_pi_sub_pi_div_three, sin_pi_sub_pi_div_three,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  have ht_eq : Real.cos (-13 * Real.pi / 12 + 4 * Real.pi / 3) = √2 / 2 := by
    rw [show (-13 * Real.pi / 12 + 4 * Real.pi / 3 : ℝ) = Real.pi / 4 by ring,
      Real.cos_pi_div_four]
  have hsqrt9 : √(3 * (4 - (1 : ℝ) ^ 2)) = 3 := by
    rw [show (3 * (4 - (1 : ℝ) ^ 2) : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hy_pos : 0 < (√3 - 1) * √2 / 4 := by nlinarith
  have hz_pos : 0 < (√3 + 1) * √2 / 4 := by positivity
  have hw_lt : (√3 - 1) * √2 / 4 < 1 / 2 := by nlinarith
  rw [hx_eq, hy_eq, hz_eq, hw_eq, ht_eq, hsqrt9]
  refine ⟨⟨by norm_num, by norm_num⟩, by positivity, hy_pos.le, hy_pos, hz_pos.le, hz_pos,
    ⟨by linarith, hw_lt⟩, by linarith, ?_, ?_, ?_, by linarith, by linarith, by linarith⟩
  · have hid : 4 * (√2 / 2) ^ 2 + 4 * 1 * ((√3 - 1) * √2 / 4) * (√2 / 2) + 1 ^ 2 = 2 + √3 := by
      calc 4 * (√2 / 2) ^ 2 + 4 * 1 * ((√3 - 1) * √2 / 4) * (√2 / 2) + 1 ^ 2
          = (√2) ^ 2 + (√3 - 1) * (√2) ^ 2 / 2 + 1 := by ring
        _ = 2 + √3 := by rw [hs2]; ring
    rw [hid]
    linarith
  · calc (3 : ℝ) < 2 * (√2) ^ 2 + 1 := by rw [hs2]; norm_num
      _ = 4 * (√2 / 2) ^ 2 + 4 * 1 * (√2 / 2) * (√2 / 2) + 1 ^ 2 := by ring
  · have hid : 4 * ((√3 + 1) * √2 / 4) ^ 2 - 4 * 1 * ((√3 - 1) * √2 / 4) * ((√3 + 1) * √2 / 4) +
        1 ^ 2 = 2 + √3 := by
      calc 4 * ((√3 + 1) * √2 / 4) ^ 2 -
            4 * 1 * ((√3 - 1) * √2 / 4) * ((√3 + 1) * √2 / 4) + 1 ^ 2
          = ((√3) ^ 2 + 2 * √3 + 1) * (√2) ^ 2 / 4 - ((√3) ^ 2 - 1) * (√2) ^ 2 / 4 + 1 := by ring
        _ = 2 + √3 := by rw [hs2, hs3]; ring
    rw [hid]
    linarith

private lemma half_le_neg_b_add_sqrt_div_four {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    1 / 2 ≤ (-b + √(3 * (4 - b ^ 2))) / 4 := by
  have hsq : (2 + b) ^ 2 ≤ 3 * (4 - b ^ 2) := by
    nlinarith [show 0 ≤ (1 - b) * (2 + b) by nlinarith]
  have hle : 2 + b ≤ √(3 * (4 - b ^ 2)) := Real.le_sqrt_of_sq_le hsq
  linarith

private lemma pos_quad_lower_bound {b z r : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hz : 0 ≤ z)
    (hr : r ≤ 1 / 2) (hq : 3 < 4 * z ^ 2 + 4 * b * r * z + b ^ 2) :
    (-b + √(3 * (4 - b ^ 2))) / 4 < z := by
  set D : ℝ := 3 * (4 - b ^ 2)
  have hDpos : 0 < D := by dsimp only [D]; nlinarith
  have hDsq : (√D) ^ 2 = D := Real.sq_sqrt hDpos.le
  set r₁ : ℝ := (-b + √D) / 4
  set r₂ : ℝ := (-b - √D) / 4
  have hsum : 4 * z ^ 2 + 2 * b * z + b ^ 2 - 3 = 4 * (z - r₁) * (z - r₂) := by
    calc 4 * z ^ 2 + 2 * b * z + b ^ 2 - 3
        = 4 * z ^ 2 + 2 * b * z + (b ^ 2 - D) / 4 := by dsimp only [D]; ring
      _ = 4 * z ^ 2 + 2 * b * z + (b ^ 2 - (√D) ^ 2) / 4 := by rw [hDsq]
      _ = 4 * (z - r₁) * (z - r₂) := by dsimp only [r₁, r₂]; ring
  have hle_half : 4 * b * r * z ≤ 2 * b * z := by
    nlinarith [show 0 ≤ b * z by positivity]
  have hprod_pos : 0 < 4 * (z - r₁) * (z - r₂) := by linarith
  have hr₂_neg : r₂ < 0 := by
    have hsqrt_pos : 0 < √D := Real.sqrt_pos.2 hDpos
    dsimp only [r₂]; linarith
  have hz_r₂_pos : 0 < z - r₂ := by linarith
  have hz_r₁_pos : 0 < z - r₁ := by nlinarith
  exact sub_pos.1 hz_r₁_pos

/-- Repaired lower bound for inequality 3 in Section 4 (`lines 743–747`): under $b \in [0, 1]$,
$z \ge 0$, $w \ge -1/2$, and $4z^2 - 4bwz + b^2 > 3$, the positive variable $z$ itself satisfies
$(-b + \sqrt{3(4 - b^2)})/4 < z$ and $1/2 \le (-b + \sqrt{3(4 - b^2)})/4$. Note that $w \ge -1/2$
(rather than $w < 1/2$) is required for the minus-signed cross term $-4bwz$: at $(b, z, w) =
(1, 2/5, -1)$, $4z^2 - 4bwz + b^2 = 81/25 > 3$ while $z < 1/2 = (-b + \sqrt{3(4 - b^2)})/4$. -/
theorem erratum_lines743_747_repaired {b z w : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (hz : 0 ≤ z)
    (hw : -1 / 2 ≤ w) (hq : 3 < 4 * z ^ 2 - 4 * b * w * z + b ^ 2) :
    (-b + √(3 * (4 - b ^ 2))) / 4 < z ∧ 1 / 2 ≤ (-b + √(3 * (4 - b ^ 2))) / 4 := by
  have hq' : 3 < 4 * z ^ 2 + 4 * b * (-w) * z + b ^ 2 := by linarith
  exact ⟨pos_quad_lower_bound hb.1 hb.2 hz (by linarith) hq',
    half_le_neg_b_add_sqrt_div_four hb.1 hb.2⟩

/-- Full repaired deduction on the `lines 743–747` branch $w \in (-1/2, 1/2)$, $x \ge 0$,
$z \ge 0$: inequalities 1 and 3 imply both $(-b + \sqrt{3(4 - b^2)})/4 < x$ and
$(-b + \sqrt{3(4 - b^2)})/4 < z$ (with the lower bound at least $1/2$). -/
theorem erratum_lines743_747_branch_repaired {b x z w : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hw : w ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2))
    (hq₁ : 3 < 4 * x ^ 2 + 4 * b * w * x + b ^ 2)
    (hq₃ : 3 < 4 * z ^ 2 - 4 * b * w * z + b ^ 2) :
    (-b + √(3 * (4 - b ^ 2))) / 4 < x ∧
      (-b + √(3 * (4 - b ^ 2))) / 4 < z ∧
      1 / 2 ≤ (-b + √(3 * (4 - b ^ 2))) / 4 :=
  ⟨pos_quad_lower_bound hb.1 hb.2 hx hw.2.le hq₁,
    (erratum_lines743_747_repaired hb hz hw.1.le hq₃).1,
    half_le_neg_b_add_sqrt_div_four hb.1 hb.2⟩

/-! ### Erratum 4: Section 4 (`line 786`) Closed-Interval Membership Discrepancy -/

/-- Counterexample to the closed-interval claim in Section 4 (`line 786`): at $\psi = \pi/3$,
both $\cos \psi = 1/2$ and $\cos(\psi - 2\pi/3) = 1/2$ belong to the closed interval
$[-1/2, 1/2]$. -/
theorem erratum_line786_counterexample :
    Real.cos (Real.pi / 3) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
      Real.cos (Real.pi / 3 - 2 * Real.pi / 3) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  have h1 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have h2 : Real.cos (Real.pi / 3 - 2 * Real.pi / 3) = 1 / 2 := by
    rw [show Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) by ring, Real.cos_neg,
      Real.cos_pi_div_three]
  rw [h1, h2]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Repaired open-interval obstruction for Section 4 (`line 786`): for every $\psi \in \mathbb{R}$,
$\cos \psi$ and $\cos(\psi - 2\pi/3)$ cannot both lie in the open interval $(-1/2, 1/2)$. -/
theorem erratum_line786_repaired (ψ : ℝ) :
    ¬ (Real.cos ψ ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2) ∧
      Real.cos (ψ - 2 * Real.pi / 3) ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) := by
  rintro ⟨ht, hw⟩
  set t : ℝ := Real.cos ψ
  set s : ℝ := Real.sin ψ
  set w : ℝ := Real.cos (ψ - 2 * Real.pi / 3)
  have hw_eq : w = -t / 2 + (√3 / 2) * s := by
    dsimp only [w, t, s]
    rw [Real.cos_sub, cos_pi_sub_pi_div_three, sin_pi_sub_pi_div_three]
    ring
  have hs3 : (√3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have htrig : t ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  have hid : t ^ 2 + t * w + w ^ 2 = 3 / 4 := by
    calc t ^ 2 + t * w + w ^ 2
        = t ^ 2 + t * (-t / 2 + (√3 / 2) * s) + (-t / 2 + (√3 / 2) * s) ^ 2 := by rw [hw_eq]
      _ = (3 / 4 : ℝ) * t ^ 2 + ((√3) ^ 2 / 4) * s ^ 2 := by ring
      _ = (3 / 4 : ℝ) * (t ^ 2 + s ^ 2) := by rw [hs3]; ring
      _ = 3 / 4 := by rw [htrig]; ring
  nlinarith [ht.1, ht.2, hw.1, hw.2]

end

end Papers.arxiv_2602_12868
