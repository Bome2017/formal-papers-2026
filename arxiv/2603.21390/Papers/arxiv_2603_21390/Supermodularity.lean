module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: David Ramirez, Elvis Cabrera, Jyrko Correa-Morris,
"Structural Redundancy in Subspace Network Coding via Atomic Decompositions",
arXiv:2603.21390, https://arxiv.org/abs/2603.21390. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2603_21390/README.md. -/

public import PaperLib.Probability.StatisticalMechanics.LatticeCorrelation
public import Papers.arxiv_2603_21390.AtomicCount

/-!
# Supermodularity of $\mathfrak{N}$ and Pseudometric Structure of $d_{\mathfrak{N}}$

Formalization of the log-supermodularity and supermodularity of the minimal atomic decomposition
count $\mathfrak{N}$, the induced pseudometric (and restricted metric) properties of
$d_{\mathfrak{N}}$, and explicit counterexamples addressing two statement discrepancies in the
source preprint:

1. **Log-convexity and supermodularity of $\mathfrak{N}$ (`Section 5.1`)**: log-convexity of the
   dimension count `atomicDecompCount` (`atomicDecompCount_sq_le_mul_of_finiteField`), step and
   multi-step shift inequalities (`atomicDecompCount_succ_mul_le_mul_succ`,
   `atomicDecompCount_shift_ineq`), log-supermodularity of $\mathfrak{N}$
   (`minAtomicCount_mul_le_inf_mul_sup`, `minAtomicCount_cast_mul_le_inf_mul_sup`,
   `isLogSupermodular_minAtomicCount`), and additive supermodularity of $\mathfrak{N}$
   (`minAtomicCount_add_le_inf_add_sup`, `minAtomicCount_cast_add_le_inf_add_sup`).
2. **Pseudometric and restricted metric properties of $d_{\mathfrak{N}}$ (`Section 5.3`)**:
   nonnegativity (`two_mul_minAtomicCount_inf_le_add`, `atomicDist_nonneg`), the triangle
   inequality (`atomicDist_triangle`), exact characterization of zero distance
   (`minAtomicCount_eq_one_iff_finrank_le_one`, `atomicDist_eq_zero_iff`,
   `atomicDist_eq_zero_iff_of_two_le`, `atomicDist_eq_zero_iff_of_two_le_right`), the
   pseudometric space on `Submodule F V` (`atomicPseudoMetricSpace`), the genuine metric space on
   subspaces of dimension at least `2` (`atomicMetricSpaceTwoLe`), and the dimension-`0`
   characterization of global point separation
   (`exists_eq_of_atomicDist_eq_zero_iff_finrank_eq_zero`).
3. **Counterexamples for source discrepancies**: general, nonzero-subspace, and concrete
   $\mathbb{F}_2^2$ counterexamples to global separation of points for $d_{\mathfrak{N}}$
   (`exists_ne_and_atomicDist_eq_zero`, `exists_ne_bot_and_ne_and_atomicDist_eq_zero`,
   `exists_ne_and_atomicDist_eq_zero_fin_two_zmod_two`), and a rational counterexample to the
   unrestricted intermediate induction inequality in the proof of log-supermodularity
   (`supermodular_proof_intermediate_counterexample`).

## Main declarations

- `Papers.arxiv_2603_21390.atomicDecompCount_sq_le_mul_of_finiteField`,
  `Papers.arxiv_2603_21390.atomicDecompCount_succ_mul_le_mul_succ`,
  `Papers.arxiv_2603_21390.atomicDecompCount_shift_ineq`,
  `Papers.arxiv_2603_21390.minAtomicCount_mul_le_inf_mul_sup`,
  `Papers.arxiv_2603_21390.minAtomicCount_cast_mul_le_inf_mul_sup`,
  `Papers.arxiv_2603_21390.isLogSupermodular_minAtomicCount`: log-convexity of `atomicDecompCount`
  and
  log-supermodularity of $\mathfrak{N}$.
- `Papers.arxiv_2603_21390.minAtomicCount_add_le_inf_add_sup`,
  `Papers.arxiv_2603_21390.minAtomicCount_cast_add_le_inf_add_sup`: additive supermodularity of
  $\mathfrak{N}$.
- `Papers.arxiv_2603_21390.two_mul_minAtomicCount_inf_le_add`,
  `Papers.arxiv_2603_21390.atomicDist_nonneg`,
  `Papers.arxiv_2603_21390.atomicDist_triangle`,
  `Papers.arxiv_2603_21390.minAtomicCount_eq_one_iff_finrank_le_one`,
  `Papers.arxiv_2603_21390.atomicDist_eq_zero_iff`,
  `Papers.arxiv_2603_21390.atomicDist_eq_zero_iff_of_two_le`,
  `Papers.arxiv_2603_21390.atomicDist_eq_zero_iff_of_two_le_right`,
  `Papers.arxiv_2603_21390.atomicPseudoMetricSpace`,
  `Papers.arxiv_2603_21390.atomicPseudoMetricSpace_dist`,
  `Papers.arxiv_2603_21390.atomicPseudoMetricSpace_edist`,
  `Papers.arxiv_2603_21390.atomicMetricSpaceTwoLe`,
  `Papers.arxiv_2603_21390.atomicMetricSpaceTwoLe_dist`,
  `Papers.arxiv_2603_21390.atomicMetricSpaceTwoLe_edist`,
  `Papers.arxiv_2603_21390.exists_eq_of_atomicDist_eq_zero_iff_finrank_eq_zero`: pseudometric and
  restricted
  metric structure of $d_{\mathfrak{N}}$.
- `Papers.arxiv_2603_21390.exists_ne_and_atomicDist_eq_zero`,
  `Papers.arxiv_2603_21390.exists_ne_bot_and_ne_and_atomicDist_eq_zero`,
  `Papers.arxiv_2603_21390.exists_ne_and_atomicDist_eq_zero_fin_two_zmod_two`,
  `Papers.arxiv_2603_21390.supermodular_proof_intermediate_counterexample`: counterexamples
  documenting
  the two source discrepancies.

## Source correspondence

- `arXiv:2603.21390`:
  - Section 5.1, Theorem `\label{thm:supermodular}` (lines 421–526):
    `atomicDecompCount_sq_le_mul_of_finiteField`, `atomicDecompCount_succ_mul_le_mul_succ`,
    `atomicDecompCount_shift_ineq`, `minAtomicCount_mul_le_inf_mul_sup`,
    `minAtomicCount_cast_mul_le_inf_mul_sup`, `isLogSupermodular_minAtomicCount`,
    `minAtomicCount_add_le_inf_add_sup`, `minAtomicCount_cast_add_le_inf_add_sup`.
  - Section 5.3 (lines 543–620):
    `two_mul_minAtomicCount_inf_le_add`, `atomicDist_nonneg`, `atomicDist_triangle`,
    `minAtomicCount_eq_one_iff_finrank_le_one`, `atomicDist_eq_zero_iff`,
    `atomicDist_eq_zero_iff_of_two_le`, `atomicDist_eq_zero_iff_of_two_le_right`,
    `atomicPseudoMetricSpace`, `atomicMetricSpaceTwoLe`,
    `exists_eq_of_atomicDist_eq_zero_iff_finrank_eq_zero`.

## Formalization Notes

- **Section 5.3 (lines 545–566, `arXiv:2603.21390`)**: The source states that $d_{\mathfrak{N}}$
  is a metric on the full lattice $\mathcal{L}(V)$ and argues in the proof of identity of
  indiscernibles that $\mathfrak{N}(S) = \mathfrak{N}(S \cap T) = \mathfrak{N}(T)$ forces
  $S = S \cap T = T$ by isotonicity. Because $\mathfrak{N}(X) = 1$ for every subspace $X$ with
  $\dim_F X \le 1$, any two distinct subspaces of dimension at most $1$ have
  $d_{\mathfrak{N}}(S, T) = 0$ (`atomicDist_eq_zero_iff`,
  `exists_ne_and_atomicDist_eq_zero`, `exists_ne_bot_and_ne_and_atomicDist_eq_zero`,
  `exists_ne_and_atomicDist_eq_zero_fin_two_zmod_two`). Thus $d_{\mathfrak{N}}$ is a pseudometric
  on $\mathcal{L}(V)$ (`atomicPseudoMetricSpace`), separates all points of $\mathcal{L}(V)$ if and
  only if $\dim_F V = 0$ (`exists_eq_of_atomicDist_eq_zero_iff_finrank_eq_zero`), and becomes a
  genuine metric when restricted to $\{S \le V : 2 \le \dim_F S\}$ (`atomicMetricSpaceTwoLe`).
- **Section 5.1 (lines 489–492, `arXiv:2603.21390`)**: In the proof of
  `\ref{thm:supermodular}`(i), the intermediate claim states that for all $t \le n_S$,
  $q^{t(n_W - n_S) + t^2} \ge \frac{(n_W + t)!(n_S - t)!}{n_W!n_S!}$, and the inductive step
  invokes $n_W + k + 1 > n_S - k$. Without the subspace-intersection condition $n_S - t \le n_W$,
  this inequality fails already at $q = 2, t = 1, n_W = 1, n_S = 5$, where $1/8 < 2/5$
  (`supermodular_proof_intermediate_counterexample`); moreover, even when $n_S - t \le n_W$ holds,
  intermediate steps $k < t$ of the induction fail whenever $n_W + 2k + 1 \le n_S$. The theorem
  statement itself (`minAtomicCount_mul_le_inf_mul_sup`) remains valid and is proved here directly
  via log-convexity of `atomicDecompCount` (`atomicDecompCount_sq_le_mul_of_finiteField` and
  `atomicDecompCount_shift_ineq`).
-/

@[expose] public section

namespace Papers.arxiv_2603_21390

open SubspaceCode

section Supermodularity

section FiniteFieldCountInequalities

/-- Log-convexity step for `atomicDecompCount` over a finite division ring $F$:
$f(k + 1)^2 \le f(k)\,f(k + 2)$ for every $k \in \mathbb{N}$. -/
theorem atomicDecompCount_sq_le_mul_of_finiteField (F : Type*) [DivisionRing F] [Finite F]
    (k : ℕ) :
    atomicDecompCount (Nat.card F) (k + 1) ^ 2 ≤
      atomicDecompCount (Nat.card F) k * atomicDecompCount (Nat.card F) (k + 2) := by
  let q := Nat.card F
  let f := atomicDecompCount q
  have hq : 2 ≤ q := Finite.one_lt_card
  have hstep1 : (k + 1) * f (k + 1) = q ^ k * (∑ i ∈ Finset.range (k + 1), q ^ i) * f k :=
    atomicDecompCount_step_mul_sum_of_finiteField F k
  have hstep2 :
      (k + 2) * f (k + 2) = q ^ (k + 1) * (∑ i ∈ Finset.range (k + 2), q ^ i) * f (k + 1) :=
    atomicDecompCount_step_mul_sum_of_finiteField F (k + 1)
  have hsum_le : ∑ i ∈ Finset.range (k + 1), q ^ i ≤ ∑ i ∈ Finset.range (k + 2), q ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_succ (k + 1)))
  have hcoeff_le :
      (k + 2) * (q ^ k * ∑ i ∈ Finset.range (k + 1), q ^ i) ≤
        (k + 1) * (q ^ (k + 1) * ∑ i ∈ Finset.range (k + 2), q ^ i) := by
    have hmul_k : k + 2 ≤ (k + 1) * q := by
      calc k + 2 ≤ (k + 1) * 2 := by omega
        _ ≤ (k + 1) * q := Nat.mul_le_mul_left (k + 1) hq
    calc (k + 2) * (q ^ k * ∑ i ∈ Finset.range (k + 1), q ^ i)
        ≤ ((k + 1) * q) * (q ^ k * ∑ i ∈ Finset.range (k + 2), q ^ i) :=
          Nat.mul_le_mul hmul_k (Nat.mul_le_mul_left (q ^ k) hsum_le)
      _ = (k + 1) * (q ^ (k + 1) * ∑ i ∈ Finset.range (k + 2), q ^ i) := by
          rw [pow_succ']
          ring
  have hmul_pos : 0 < (k + 1) * (k + 2) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos (k + 1))
  refine Nat.le_of_mul_le_mul_left ?_ hmul_pos
  calc (k + 1) * (k + 2) * f (k + 1) ^ 2
      = ((k + 2) * f (k + 1)) * ((k + 1) * f (k + 1)) := by ring
    _ = ((k + 2) * f (k + 1)) * (q ^ k * (∑ i ∈ Finset.range (k + 1), q ^ i) * f k) := by
        rw [hstep1]
    _ = ((k + 2) * (q ^ k * ∑ i ∈ Finset.range (k + 1), q ^ i)) * (f k * f (k + 1)) := by ring
    _ ≤ ((k + 1) * (q ^ (k + 1) * ∑ i ∈ Finset.range (k + 2), q ^ i)) *
          (f k * f (k + 1)) :=
        Nat.mul_le_mul_right (f k * f (k + 1)) hcoeff_le
    _ = ((k + 1) * f k) * (q ^ (k + 1) * (∑ i ∈ Finset.range (k + 2), q ^ i) * f (k + 1)) := by
        ring
    _ = ((k + 1) * f k) * ((k + 2) * f (k + 2)) := by rw [← hstep2]
    _ = (k + 1) * (k + 2) * (f k * f (k + 2)) := by ring

/-- Single-step shift inequality for `atomicDecompCount`: whenever $k \le m$,
$f(k + 1)\,f(m) \le f(k)\,f(m + 1)$ over any finite division ring $F$. -/
theorem atomicDecompCount_succ_mul_le_mul_succ (F : Type*) [DivisionRing F] [Finite F]
    {k m : ℕ} (hkm : k ≤ m) :
    atomicDecompCount (Nat.card F) (k + 1) * atomicDecompCount (Nat.card F) m ≤
      atomicDecompCount (Nat.card F) k * atomicDecompCount (Nat.card F) (m + 1) := by
  let f := atomicDecompCount (Nat.card F)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero =>
    rw [Nat.add_zero]
    exact (mul_comm (f (k + 1)) (f k)).le
  | succ d ih =>
    have ih' : f (k + 1) * f (k + d) ≤ f k * f (k + d + 1) := ih (Nat.le_add_right k d)
    have hsq := atomicDecompCount_sq_le_mul_of_finiteField F (k + d)
    have hpos : 0 < f (k + d) := atomicDecompCount_pos_of_finiteField F (k + d)
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc f (k + 1) * f (k + (d + 1)) * f (k + d)
        = (f (k + 1) * f (k + d)) * f (k + d + 1) := by
          simp only [← add_assoc]; ring
      _ ≤ (f k * f (k + d + 1)) * f (k + d + 1) := Nat.mul_le_mul_right _ ih'
      _ = f k * f (k + d + 1) ^ 2 := by ring
      _ ≤ f k * (f (k + d) * f (k + d + 2)) := Nat.mul_le_mul_left _ hsq
      _ = f k * f (k + (d + 1) + 1) * f (k + d) := by
          simp only [← add_assoc]; ring

/-- Multi-step outward shift inequality for `atomicDecompCount`: whenever $t \le a \le b$,
$f(a)\,f(b) \le f(a - t)\,f(b + t)$ over any finite division ring $F$. -/
theorem atomicDecompCount_shift_ineq (F : Type*) [DivisionRing F] [Finite F]
    {t a b : ℕ} (hta : t ≤ a) (hab : a ≤ b) :
    atomicDecompCount (Nat.card F) a * atomicDecompCount (Nat.card F) b ≤
      atomicDecompCount (Nat.card F) (a - t) * atomicDecompCount (Nat.card F) (b + t) := by
  let f := atomicDecompCount (Nat.card F)
  induction t with
  | zero => simp
  | succ t ih =>
    have hta' : t ≤ a := Nat.le_of_succ_le hta
    have ih' := ih hta'
    have hkm : a - (t + 1) ≤ b + t := by omega
    have hstep := atomicDecompCount_succ_mul_le_mul_succ F hkm
    have ha_eq : a - (t + 1) + 1 = a - t := by omega
    have hb_eq : b + t + 1 = b + (t + 1) := by omega
    rw [ha_eq, hb_eq] at hstep
    exact ih'.trans hstep

end FiniteFieldCountInequalities

section SubspaceSupermodularity

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Log-supermodularity of $\mathfrak{N}$ on the subspace lattice:
$\mathfrak{N}(S)\,\mathfrak{N}(T) \le \mathfrak{N}(S \cap T)\,\mathfrak{N}(S + T)$ in
$\mathbb{N}$. -/
theorem minAtomicCount_mul_le_inf_mul_sup (S T : Submodule F V) :
    minAtomicCount S * minAtomicCount T ≤ minAtomicCount (S ⊓ T) * minAtomicCount (S ⊔ T) := by
  rw [minAtomicCount_eq_atomicDecompCount S, minAtomicCount_eq_atomicDecompCount T,
    minAtomicCount_eq_atomicDecompCount (S ⊓ T), minAtomicCount_eq_atomicDecompCount (S ⊔ T)]
  have hgrass : Module.finrank F ↥(S ⊔ T) + Module.finrank F ↥(S ⊓ T) =
      Module.finrank F S + Module.finrank F T :=
    Submodule.finrank_sup_add_finrank_inf_eq S T
  have hinf_le_S : Module.finrank F ↥(S ⊓ T) ≤ Module.finrank F S :=
    Submodule.finrank_mono inf_le_left
  have hinf_le_T : Module.finrank F ↥(S ⊓ T) ≤ Module.finrank F T :=
    Submodule.finrank_mono inf_le_right
  rcases le_total (Module.finrank F S) (Module.finrank F T) with hST | hTS
  · let t := Module.finrank F S - Module.finrank F ↥(S ⊓ T)
    have ht_le : t ≤ Module.finrank F S := Nat.sub_le _ _
    have hsub : Module.finrank F S - t = Module.finrank F ↥(S ⊓ T) := by omega
    have hadd : Module.finrank F T + t = Module.finrank F ↥(S ⊔ T) := by omega
    simpa [hsub, hadd] using atomicDecompCount_shift_ineq F ht_le hST
  · let t := Module.finrank F T - Module.finrank F ↥(S ⊓ T)
    have ht_le : t ≤ Module.finrank F T := Nat.sub_le _ _
    have hsub : Module.finrank F T - t = Module.finrank F ↥(S ⊓ T) := by omega
    have hadd : Module.finrank F S + t = Module.finrank F ↥(S ⊔ T) := by omega
    have hineq := atomicDecompCount_shift_ineq F ht_le hTS
    rw [hsub, hadd] at hineq
    calc atomicDecompCount (Nat.card F) (Module.finrank F S) *
          atomicDecompCount (Nat.card F) (Module.finrank F T)
        = atomicDecompCount (Nat.card F) (Module.finrank F T) *
            atomicDecompCount (Nat.card F) (Module.finrank F S) := mul_comm _ _
      _ ≤ atomicDecompCount (Nat.card F) (Module.finrank F ↥(S ⊓ T)) *
            atomicDecompCount (Nat.card F) (Module.finrank F ↥(S ⊔ T)) := hineq

/-- Real-valued log-supermodularity of $\mathfrak{N}$:
$(\mathfrak{N}(S) : \mathbb{R})\,(\mathfrak{N}(T) : \mathbb{R}) \le
(\mathfrak{N}(S \cap T) : \mathbb{R})\,(\mathfrak{N}(S + T) : \mathbb{R})$. -/
theorem minAtomicCount_cast_mul_le_inf_mul_sup (S T : Submodule F V) :
    (minAtomicCount S : ℝ) * (minAtomicCount T : ℝ) ≤
      (minAtomicCount (S ⊓ T) : ℝ) * (minAtomicCount (S ⊔ T) : ℝ) := by
  exact_mod_cast minAtomicCount_mul_le_inf_mul_sup S T

/-- The real-valued weight $S \mapsto (\mathfrak{N}(S) : \mathbb{R})$ satisfies
`ProbabilityTheory.IsLogSupermodular` on the subspace lattice `Submodule F V`. -/
theorem isLogSupermodular_minAtomicCount :
    ProbabilityTheory.IsLogSupermodular (fun S : Submodule F V ↦ (minAtomicCount S : ℝ)) := by
  refine ⟨fun S ↦ Nat.cast_nonneg _, fun S T ↦ ?_⟩
  rw [mul_comm (minAtomicCount (S ⊔ T) : ℝ)]
  exact minAtomicCount_cast_mul_le_inf_mul_sup S T

/-- Supermodularity of $\mathfrak{N}$ on the subspace lattice:
$\mathfrak{N}(S) + \mathfrak{N}(T) \le \mathfrak{N}(S \cap T) + \mathfrak{N}(S + T)$ in
$\mathbb{N}$. -/
theorem minAtomicCount_add_le_inf_add_sup (S T : Submodule F V) :
    minAtomicCount S + minAtomicCount T ≤ minAtomicCount (S ⊓ T) + minAtomicCount (S ⊔ T) := by
  have hpos : 0 < minAtomicCount (S ⊓ T) := minAtomicCount_pos (S ⊓ T)
  have hL : minAtomicCount (S ⊓ T) ≤ minAtomicCount S := minAtomicCount_mono inf_le_left
  have hR : minAtomicCount (S ⊓ T) ≤ minAtomicCount T := minAtomicCount_mono inf_le_right
  have hmul := minAtomicCount_mul_le_inf_mul_sup S T
  let c := minAtomicCount (S ⊓ T)
  let x := minAtomicCount S - c
  let y := minAtomicCount T - c
  have hS_eq : minAtomicCount S = c + x := (Nat.add_sub_of_le hL).symm
  have hT_eq : minAtomicCount T = c + y := (Nat.add_sub_of_le hR).symm
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc c * (minAtomicCount S + minAtomicCount T)
      ≤ c * (minAtomicCount S + minAtomicCount T) + x * y := Nat.le_add_right _ _
    _ = minAtomicCount S * minAtomicCount T + c * c := by rw [hS_eq, hT_eq]; ring
    _ ≤ c * minAtomicCount (S ⊔ T) + c * c := Nat.add_le_add_right hmul (c * c)
    _ = c * (c + minAtomicCount (S ⊔ T)) := by ring

/-- Real-valued supermodularity of $\mathfrak{N}$:
$(\mathfrak{N}(S) : \mathbb{R}) + (\mathfrak{N}(T) : \mathbb{R}) \le
(\mathfrak{N}(S \cap T) : \mathbb{R}) + (\mathfrak{N}(S + T) : \mathbb{R})$. -/
theorem minAtomicCount_cast_add_le_inf_add_sup (S T : Submodule F V) :
    (minAtomicCount S : ℝ) + (minAtomicCount T : ℝ) ≤
      (minAtomicCount (S ⊓ T) : ℝ) + (minAtomicCount (S ⊔ T) : ℝ) := by
  exact_mod_cast minAtomicCount_add_le_inf_add_sup S T

end SubspaceSupermodularity

end Supermodularity

section PseudometricProperties

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Twice the minimal atomic decomposition count of $S \cap T$ never exceeds
$\mathfrak{N}(S) + \mathfrak{N}(T)$. -/
theorem two_mul_minAtomicCount_inf_le_add (S T : Submodule F V) :
    2 * minAtomicCount (S ⊓ T) ≤ minAtomicCount S + minAtomicCount T := by
  have hL : minAtomicCount (S ⊓ T) ≤ minAtomicCount S := minAtomicCount_mono inf_le_left
  have hR : minAtomicCount (S ⊓ T) ≤ minAtomicCount T := minAtomicCount_mono inf_le_right
  omega

/-- The $\mathfrak{N}$-induced distance $d_{\mathfrak{N}}(S, T)$ is nonnegative. -/
theorem atomicDist_nonneg (S T : Submodule F V) : 0 ≤ atomicDist S T := by
  rw [atomicDist_def]
  have hle : (2 * minAtomicCount (S ⊓ T) : ℝ) ≤ (minAtomicCount S + minAtomicCount T : ℝ) := by
    exact_mod_cast two_mul_minAtomicCount_inf_le_add S T
  linarith

/-- Triangle inequality for the $\mathfrak{N}$-induced distance:
$d_{\mathfrak{N}}(S, U) \le d_{\mathfrak{N}}(S, T) + d_{\mathfrak{N}}(T, U)$. -/
theorem atomicDist_triangle (S T U : Submodule F V) :
    atomicDist S U ≤ atomicDist S T + atomicDist T U := by
  rw [atomicDist_def, atomicDist_def, atomicDist_def]
  have hsuper := minAtomicCount_add_le_inf_add_sup (S ⊓ T) (T ⊓ U)
  have hinf_le : (S ⊓ T) ⊓ (T ⊓ U) ≤ S ⊓ U :=
    le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
  have hsup_le : (S ⊓ T) ⊔ (T ⊓ U) ≤ T := sup_le inf_le_right inf_le_left
  have h1 : minAtomicCount ((S ⊓ T) ⊓ (T ⊓ U)) ≤ minAtomicCount (S ⊓ U) :=
    minAtomicCount_mono hinf_le
  have h2 : minAtomicCount ((S ⊓ T) ⊔ (T ⊓ U)) ≤ minAtomicCount T :=
    minAtomicCount_mono hsup_le
  have hkey :
      (minAtomicCount (S ⊓ T) : ℝ) + (minAtomicCount (T ⊓ U) : ℝ) ≤
        (minAtomicCount (S ⊓ U) : ℝ) + (minAtomicCount T : ℝ) := by
    exact_mod_cast hsuper.trans (Nat.add_le_add h1 h2)
  linarith

/-- A subspace $S \le V$ has $\mathfrak{N}(S) = 1$ if and only if $\dim_F S \le 1$. -/
theorem minAtomicCount_eq_one_iff_finrank_le_one (S : Submodule F V) :
    minAtomicCount S = 1 ↔ Module.finrank F S ≤ 1 := by
  refine ⟨fun h1 ↦ ?_, minAtomicCount_eq_one_of_finrank_le_one⟩
  by_contra hgt
  have h2 : 1 < Module.finrank F S := Nat.lt_of_not_ge hgt
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hlt := atomicDecompCount_strictMonoOn_of_finiteField F (le_refl 1) h2.le h2
  rw [atomicDecompCount_one hq, ← minAtomicCount_eq_atomicDecompCount S, h1] at hlt
  exact (lt_irrefl 1 hlt).elim

/-- Exact characterization of vanishing $\mathfrak{N}$-induced distance:
$d_{\mathfrak{N}}(S, T) = 0$ if and only if either $S = T$ or both $S$ and $T$ have dimension at
most `1`. -/
theorem atomicDist_eq_zero_iff {S T : Submodule F V} :
    atomicDist S T = 0 ↔ S = T ∨ (Module.finrank F S ≤ 1 ∧ Module.finrank F T ≤ 1) := by
  constructor
  · intro h0
    by_cases hle : Module.finrank F S ≤ 1 ∧ Module.finrank F T ≤ 1
    · exact Or.inr hle
    · refine Or.inl ?_
      rw [atomicDist_def] at h0
      have hL : (minAtomicCount (S ⊓ T) : ℝ) ≤ (minAtomicCount S : ℝ) := by
        exact_mod_cast minAtomicCount_mono (inf_le_left : S ⊓ T ≤ S)
      have hR : (minAtomicCount (S ⊓ T) : ℝ) ≤ (minAtomicCount T : ℝ) := by
        exact_mod_cast minAtomicCount_mono (inf_le_right : S ⊓ T ≤ T)
      have heqS : minAtomicCount (S ⊓ T) = minAtomicCount S :=
        Nat.cast_injective (R := ℝ) (by linarith)
      have heqT : minAtomicCount (S ⊓ T) = minAtomicCount T :=
        Nat.cast_injective (R := ℝ) (by linarith)
      have hne_one : minAtomicCount (S ⊓ T) ≠ 1 := by
        intro h1
        apply hle
        refine ⟨(minAtomicCount_eq_one_iff_finrank_le_one S).mp (heqS.symm.trans h1),
          (minAtomicCount_eq_one_iff_finrank_le_one T).mp (heqT.symm.trans h1)⟩
      have hinf_ge_one : 1 ≤ Module.finrank F ↥(S ⊓ T) := by
        by_contra hlt
        have hle1 : Module.finrank F ↥(S ⊓ T) ≤ 1 := Nat.lt_of_not_ge hlt |>.le
        exact hne_one ((minAtomicCount_eq_one_iff_finrank_le_one (S ⊓ T)).mpr hle1)
      have hinf_eq_S : S ⊓ T = S := by
        rcases eq_or_lt_of_le (inf_le_left : S ⊓ T ≤ S) with h | hlt
        · exact h
        · exact absurd (minAtomicCount_lt_of_lt_of_one_le hinf_ge_one hlt)
            (by rw [heqS]; exact lt_irrefl _)
      have hinf_eq_T : S ⊓ T = T := by
        rcases eq_or_lt_of_le (inf_le_right : S ⊓ T ≤ T) with h | hlt
        · exact h
        · exact absurd (minAtomicCount_lt_of_lt_of_one_le hinf_ge_one hlt)
            (by rw [heqT]; exact lt_irrefl _)
      exact hinf_eq_S.symm.trans hinf_eq_T
  · rintro (rfl | ⟨hS, hT⟩)
    · exact atomicDist_self S
    · have hinf : Module.finrank F ↥(S ⊓ T) ≤ 1 :=
        (Submodule.finrank_mono (inf_le_left : S ⊓ T ≤ S)).trans hS
      rw [atomicDist_def, minAtomicCount_eq_one_of_finrank_le_one hS,
        minAtomicCount_eq_one_of_finrank_le_one hT,
        minAtomicCount_eq_one_of_finrank_le_one hinf]
      norm_num

/-- On subspaces of dimension at least `2`, vanishing $\mathfrak{N}$-induced distance implies
equality: $2 \le \dim_F S \implies (d_{\mathfrak{N}}(S, T) = 0 \iff S = T)$. -/
theorem atomicDist_eq_zero_iff_of_two_le {S T : Submodule F V} (hS : 2 ≤ Module.finrank F S) :
    atomicDist S T = 0 ↔ S = T := by
  rw [atomicDist_eq_zero_iff]
  refine ⟨fun h ↦ h.elim id fun ⟨hS1, _⟩ ↦ by omega, fun h ↦ Or.inl h⟩

/-- Symmetric separation criterion: $2 \le \dim_F T \implies (d_{\mathfrak{N}}(S, T) = 0 \iff
S = T)$. -/
theorem atomicDist_eq_zero_iff_of_two_le_right {S T : Submodule F V} (hT : 2 ≤ Module.finrank F T) :
    atomicDist S T = 0 ↔ S = T := by
  rw [atomicDist_comm, atomicDist_eq_zero_iff_of_two_le hT, eq_comm]

end PseudometricProperties

section MetricStructures

/-- The $\mathfrak{N}$-induced distance equips the full subspace lattice `Submodule F V` with a
`PseudoMetricSpace` structure. -/
@[instance_reducible]
noncomputable def atomicPseudoMetricSpace (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    PseudoMetricSpace (Submodule F V) where
  dist := atomicDist
  dist_self := atomicDist_self
  dist_comm := atomicDist_comm
  dist_triangle := atomicDist_triangle

/-- The distance function of `atomicPseudoMetricSpace F V` is `atomicDist`. -/
@[simp, grind =]
theorem atomicPseudoMetricSpace_dist {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (S T : Submodule F V) :
    (atomicPseudoMetricSpace F V).dist S T = atomicDist S T := rfl

/-- The extended distance function of `atomicPseudoMetricSpace F V` is
`ENNReal.ofReal (atomicDist S T)`. -/
theorem atomicPseudoMetricSpace_edist {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (S T : Submodule F V) :
    (atomicPseudoMetricSpace F V).edist S T = ENNReal.ofReal (atomicDist S T) :=
  (atomicPseudoMetricSpace F V).edist_dist S T

/-- Restricted to subspaces of dimension at least `2`, the $\mathfrak{N}$-induced distance induces
a genuine `MetricSpace` structure. -/
@[instance_reducible]
noncomputable def atomicMetricSpaceTwoLe (F V : Type*) [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    MetricSpace {S : Submodule F V // 2 ≤ Module.finrank F S} where
  dist S T := atomicDist S.1 T.1
  dist_self S := atomicDist_self S.1
  dist_comm S T := atomicDist_comm S.1 T.1
  dist_triangle S T U := atomicDist_triangle S.1 T.1 U.1
  eq_of_dist_eq_zero {S T} h :=
    Subtype.ext ((atomicDist_eq_zero_iff_of_two_le S.2).mp h)

/-- The distance function of `atomicMetricSpaceTwoLe F V` is `atomicDist` on underlying subspaces.
-/
@[simp, grind =]
theorem atomicMetricSpaceTwoLe_dist {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S T : {S : Submodule F V // 2 ≤ Module.finrank F S}) :
    (atomicMetricSpaceTwoLe F V).dist S T = atomicDist S.1 T.1 := rfl

/-- The extended distance function of `atomicMetricSpaceTwoLe F V` is
`ENNReal.ofReal (atomicDist S.1 T.1)`. -/
theorem atomicMetricSpaceTwoLe_edist {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S T : {S : Submodule F V // 2 ≤ Module.finrank F S}) :
    (atomicMetricSpaceTwoLe F V).edist S T = ENNReal.ofReal (atomicDist S.1 T.1) :=
  (atomicMetricSpaceTwoLe F V).edist_dist S T

end MetricStructures

section SourceErrataCounterexamples

section GeneralDivisionRingErrata

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Counterexample showing that $d_{\mathfrak{N}}$ fails identity of indiscernibles on the full
subspace lattice whenever $1 \le \dim_F V$: there exist distinct subspaces $S \ne T$ with
$d_{\mathfrak{N}}(S, T) = 0$. -/
theorem exists_ne_and_atomicDist_eq_zero (hdim : 1 ≤ Module.finrank F V) :
    ∃ S T : Submodule F V, S ≠ T ∧ atomicDist S T = 0 := by
  let b := Module.finBasis F V
  let i₀ : Fin (Module.finrank F V) := ⟨0, hdim⟩
  let T : Submodule F V := Submodule.span F {b i₀}
  have hT_ne : T ≠ ⊥ := Submodule.span_singleton_eq_bot.not.mpr (b.ne_zero i₀)
  have hT_dim : Module.finrank F T = 1 := finrank_span_singleton (b.ne_zero i₀)
  refine ⟨⊥, T, hT_ne.symm, ?_⟩
  rw [atomicDist_def, bot_inf_eq, minAtomicCount_bot,
    minAtomicCount_eq_one_of_finrank_le_one hT_dim.le]
  norm_num

/-- Nonzero-subspace counterexample showing that $d_{\mathfrak{N}}$ fails identity of
indiscernibles even among nontrivial subspaces whenever $2 \le \dim_F V$: there exist distinct
nonzero subspaces $S, T \ne \bot$ with $d_{\mathfrak{N}}(S, T) = 0$. -/
theorem exists_ne_bot_and_ne_and_atomicDist_eq_zero (hdim : 2 ≤ Module.finrank F V) :
    ∃ S T : Submodule F V, S ≠ ⊥ ∧ T ≠ ⊥ ∧ S ≠ T ∧ atomicDist S T = 0 := by
  let b := Module.finBasis F V
  let i₀ : Fin (Module.finrank F V) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank F V) := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := fun h ↦ by simpa [i₀, i₁] using congrArg Fin.val h
  let S : Submodule F V := Submodule.span F {b i₀}
  let T : Submodule F V := Submodule.span F {b i₁}
  have hS_ne : S ≠ ⊥ := Submodule.span_singleton_eq_bot.not.mpr (b.ne_zero i₀)
  have hT_ne : T ≠ ⊥ := Submodule.span_singleton_eq_bot.not.mpr (b.ne_zero i₁)
  have hS_dim : Module.finrank F S = 1 := finrank_span_singleton (b.ne_zero i₀)
  have hT_dim : Module.finrank F T = 1 := finrank_span_singleton (b.ne_zero i₁)
  have hST_ne : S ≠ T := by
    intro heq
    have hmem : b i₀ ∈ T := heq ▸ Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congrArg (fun v ↦ b.repr v i₀) hc
    simp only [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] at h0
    rw [Finsupp.single_eq_of_ne hi_ne] at h0
    exact zero_ne_one h0
  have hinf_dim : Module.finrank F ↥(S ⊓ T) ≤ 1 :=
    (Submodule.finrank_mono (inf_le_left : S ⊓ T ≤ S)).trans hS_dim.le
  refine ⟨S, T, hS_ne, hT_ne, hST_ne, ?_⟩
  rw [atomicDist_def, minAtomicCount_eq_one_of_finrank_le_one hS_dim.le,
    minAtomicCount_eq_one_of_finrank_le_one hT_dim.le,
    minAtomicCount_eq_one_of_finrank_le_one hinf_dim]
  norm_num

end GeneralDivisionRingErrata

/-- On a finite-dimensional vector space $V$ over a division ring $F$, $d_{\mathfrak{N}}$
separates all pairs of points in `Submodule F V` if and only if $\dim_F V = 0$. -/
theorem exists_eq_of_atomicDist_eq_zero_iff_finrank_eq_zero {F V : Type*} [DivisionRing F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    (∀ S T : Submodule F V, atomicDist S T = 0 → S = T) ↔ Module.finrank F V = 0 := by
  constructor
  · intro hsep
    by_contra hne
    have hge : 1 ≤ Module.finrank F V := Nat.pos_of_ne_zero hne
    obtain ⟨S, T, hne_ST, hdist⟩ := exists_ne_and_atomicDist_eq_zero (F := F) (V := V) hge
    exact hne_ST (hsep S T hdist)
  · intro h0 S T _
    have hS : S = ⊥ := Submodule.finrank_eq_zero.mp
      (Nat.eq_zero_of_le_zero (h0 ▸ Submodule.finrank_le S))
    have hT : T = ⊥ := Submodule.finrank_eq_zero.mp
      (Nat.eq_zero_of_le_zero (h0 ▸ Submodule.finrank_le T))
    exact hS.trans hT.symm

/-- Concrete counterexample over $\mathbb{F}_2^2$: the coordinate lines $\langle e_0 \rangle$ and
$\langle e_1 \rangle$ are distinct nonzero subspaces at $d_{\mathfrak{N}}$-distance zero. -/
theorem exists_ne_and_atomicDist_eq_zero_fin_two_zmod_two :
    ∃ S T : Submodule (ZMod 2) (Fin 2 → ZMod 2),
      S ≠ ⊥ ∧ T ≠ ⊥ ∧ S ≠ T ∧ atomicDist S T = 0 := by
  let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
  let e₁ : Fin 2 → ZMod 2 := Pi.single 1 1
  let L₀ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₀}
  let L₁ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {e₁}
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congr_fun h 1
  have hL₀_ne : L₀ ≠ ⊥ := Submodule.span_singleton_eq_bot.not.mpr he₀
  have hL₁_ne : L₁ ≠ ⊥ := Submodule.span_singleton_eq_bot.not.mpr he₁
  have hL₀_dim : Module.finrank (ZMod 2) L₀ = 1 := finrank_span_singleton he₀
  have hL₁_dim : Module.finrank (ZMod 2) L₁ = 1 := finrank_span_singleton he₁
  have hne : L₀ ≠ L₁ := by
    intro heq
    have hmem : e₀ ∈ L₁ := heq ▸ Submodule.subset_span (Set.mem_singleton _)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have h0 := congr_fun hc 0
    simp [e₀, e₁] at h0
  have hinf_dim : Module.finrank (ZMod 2) ↥(L₀ ⊓ L₁) ≤ 1 :=
    (Submodule.finrank_mono (inf_le_left : L₀ ⊓ L₁ ≤ L₀)).trans hL₀_dim.le
  refine ⟨L₀, L₁, hL₀_ne, hL₁_ne, hne, ?_⟩
  rw [atomicDist_def, minAtomicCount_eq_one_of_finrank_le_one hL₀_dim.le,
    minAtomicCount_eq_one_of_finrank_le_one hL₁_dim.le,
    minAtomicCount_eq_one_of_finrank_le_one hinf_dim]
  norm_num

/-- Rational counterexample showing that the unrestricted intermediate inequality
$q^{t(n_W - n_S) + t^2} \ge \frac{(n_W + t)!(n_S - t)!}{n_W!n_S!}$ for $t \le n_S$ fails at
$q = 2$, $t = 1$, $n_W = 1$, $n_S = 5$ ($1/8 < 2/5$). -/
theorem supermodular_proof_intermediate_counterexample :
    (2 : ℚ) ^ ((1 : ℤ) * ((1 : ℤ) - 5) + 1 ^ 2) <
      (((1 + 1).factorial * (5 - 1).factorial : ℕ) : ℚ) /
        (((1).factorial * (5).factorial : ℕ) : ℚ) := by
  norm_num

end SourceErrataCounterexamples

end Papers.arxiv_2603_21390
