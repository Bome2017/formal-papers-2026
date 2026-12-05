module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Geller, Michal Misiurewicz, "Sparse
   metric spaces and sparse ends", arXiv:2606.12202, https://arxiv.org/abs/2606.12202. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12202.Defs

/-!
# $\alpha$-Connectedness, Excision of Balls, and Quasi-Isometry Invariance

This module formalizes the first part of Section 4 (`\label{ends}`, `sparse.tex`, lines 683–860)
of William Geller and Michał Misiurewicz, *Sparse metric spaces and sparse ends*
(`arXiv:2606.12202v1`):

* **Remark 4.1 (`sparse.tex:705–712`)**:
  * `(i)` `isAlphaKConnected_alphaKComponent`, `subset_alphaKComponent_of_isAlphaKConnected`:
    $(\alpha, K)$-components of $S$ are the maximal $(\alpha, K)$-connected subsets of $S$.
  * `(ii)` `IsAlphaKConnected.mono_K`: monotonicity in $K$.
  * `(iii)` `exists_isAlphaKClose_of_union`: any decomposition $S = A \cup B$ of an
    $(\alpha, K)$-connected set into nonempty subsets admits an $(\alpha, K)$-close pair
    $x \in A, y \in B$.
  * `(iv)` `IsAlphaKConnected.union_of_isAlphaKClose`: union of two $(\alpha, K)$-connected sets
    linked by an $(\alpha, K)$-close pair is $(\alpha, K)$-connected.
* **Remark 4.2 (`\label{l1}`, `sparse.tex:714–719`)**:
  * `remark_4_2_isAlphaKConnected_range_iff`: an increasing sequence in $[0, \infty)$ is
    $(\alpha, K)$-connected if and only if consecutive terms $x_i, x_{i+1}$ are
    $(\alpha, K)$-close.
* **Lemma 4.3 (`sparse.tex:723–772`)**:
  * `isAlphaKChained_diff_ball_of_isAlphaKChained`, `lemma_4_3_diff_ball_isAlphaKConnected`,
    `lemma_4_3_of_diff_ball_isAlphaKConnected`, `lemma_4_3_isAlphaConnected_iff_diff_ball`:
    quantitative and qualitative equivalence of $\alpha$-connectedness of $S$ and
    $S \setminus B(x_0, R)$.
* **Proposition 4.4, Example 4.5, and Corollary 4.6
  (`sparse.tex:774–860`)**:
  * `proposition_4_4_quantitative_outside_ball`, `proposition_4_4_quantitative_global`,
    `proposition_4_4_isAlphaConnected_image`: quasi-isometry invariance of
    $\alpha$-connectedness.
  * `not_proposition_4_4_unshifted_formula_at_basepoint`,
    `not_corollary_4_6_unshifted_formula_of_pos_dist`: counterexamples when the basepoint lies in
    $S$, $d(x_0, y_0) = 0$, or $0 < d(x_0, y_0) < 1$ in the unshifted quantitative bound.
  * `corollary_4_6_basepoint_invariance`: basepoint independence of $\alpha$-connectedness.
  * `isAlphaConnected_squaresSet`, `example_4_5_lipschitz_not_isAlphaConnected`: a $1$-Lipschitz
    image of the $(1/2)$-connected set $\{i^2 : i \in \mathbb{N}\}$ that fails to be
    $(1/2)$-connected.
* **Remark 4.10 (`sparse.tex:994–998`)**:
  * `remark_4_10_isAlphaConnected_zero_iff_coarse_connected`,
    `remark_4_10_isAlphaConnected_zero_iff_reflTransGen`, `realAlphaKRay_zero_alpha`: equivalence
    of $0$-connectedness with Gromov's metric coarse (long-range / $R$-chain) connectedness.
-/

public section

namespace Papers.arxiv_2606_12202

open Set Filter Topology

section AlphaConnectedBasic

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-! ### $(\alpha, K)$-Closeness, Chaining, Components, and Remark 4.1 -/

theorem IsAlphaKClose.refl {x₀ : X} {α K : ℝ} (hK : 0 ≤ K) (x : X) :
    IsAlphaKClose x₀ α K x x := by
  rw [isAlphaKClose_iff, dist_self, min_self]
  have hpow : 0 ≤ dist x x₀ ^ α := Real.rpow_nonneg dist_nonneg α
  positivity

theorem IsAlphaKClose.isAlphaKChained {x₀ : X} {α K : ℝ} {S : Set X} {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (h : IsAlphaKClose x₀ α K x y) :
    IsAlphaKChained x₀ α K S x y := by
  rw [isAlphaKChained_iff]
  exact ⟨hx, hy, Relation.ReflTransGen.single ⟨hx, hy, h⟩⟩

theorem IsAlphaKChained.left_mem {x₀ : X} {α K : ℝ} {S : Set X} {x y : X}
    (h : IsAlphaKChained x₀ α K S x y) : x ∈ S :=
  (isAlphaKChained_iff.mp h).1

theorem IsAlphaKChained.right_mem {x₀ : X} {α K : ℝ} {S : Set X} {x y : X}
    (h : IsAlphaKChained x₀ α K S x y) : y ∈ S :=
  (isAlphaKChained_iff.mp h).2.1

theorem alphaKComponent_subset {x₀ : X} {α K : ℝ} {S : Set X} {x : X} :
    alphaKComponent x₀ α K S x ⊆ S := by
  intro y hy
  rw [mem_alphaKComponent_iff] at hy
  exact hy.right_mem

theorem mem_alphaKComponent_self {x₀ : X} {α K : ℝ} {S : Set X} {x : X} (hx : x ∈ S) :
    x ∈ alphaKComponent x₀ α K S x := by
  rw [mem_alphaKComponent_iff]
  exact IsAlphaKChained.refl hx

private theorem isAlphaKChained_in_alphaKComponent {x₀ : X} {α K : ℝ} {S : Set X} {x y z : X}
    (hxy : IsAlphaKChained x₀ α K S x y) (hyz : IsAlphaKChained x₀ α K S y z) :
    IsAlphaKChained x₀ α K (alphaKComponent x₀ α K S x) y z := by
  rw [isAlphaKChained_iff] at hyz
  rcases hyz with ⟨-, -, hrel⟩
  induction hrel with
  | refl =>
    exact IsAlphaKChained.refl (mem_alphaKComponent_iff.mpr hxy)
  | @tail b c _ hbc ih =>
    have hxb : IsAlphaKChained x₀ α K S x b := mem_alphaKComponent_iff.mp ih.right_mem
    have hxc : IsAlphaKChained x₀ α K S x c :=
      hxb.trans (hbc.2.2.isAlphaKChained hbc.1 hbc.2.1)
    exact ih.trans (hbc.2.2.isAlphaKChained
      (mem_alphaKComponent_iff.mpr hxb) (mem_alphaKComponent_iff.mpr hxc))

/-- **Remark 4.1 (i), connectedness (`sparse.tex:705–706`)**: every $(\alpha, K)$-component of $S$
is $(\alpha, K)$-connected. -/
theorem isAlphaKConnected_alphaKComponent {x₀ : X} {α K : ℝ} {S : Set X} (x : X) :
    IsAlphaKConnected x₀ α K (alphaKComponent x₀ α K S x) := by
  rw [isAlphaKConnected_iff]
  intro y hy z hz
  rw [mem_alphaKComponent_iff] at hy hz
  exact isAlphaKChained_in_alphaKComponent hy (hy.symm.trans hz)

/-- **Remark 4.1 (i), maximality (`sparse.tex:705–706`)**: any $(\alpha, K)$-connected subset
$A \subseteq S$ containing $x$ is contained in the $(\alpha, K)$-component of $x$ in $S$. -/
theorem subset_alphaKComponent_of_isAlphaKConnected {x₀ : X} {α K : ℝ} {S A : Set X} {x : X}
    (hAS : A ⊆ S) (hA : IsAlphaKConnected x₀ α K A) (hx : x ∈ A) :
    A ⊆ alphaKComponent x₀ α K S x := by
  intro y hy
  rw [mem_alphaKComponent_iff]
  rw [isAlphaKConnected_iff] at hA
  exact (hA x hx y hy).mono_set hAS

/-- **Remark 4.1 (ii) (`sparse.tex:707`)**: if $S$ is $(\alpha, K)$-connected and $K \le K'$, then
$S$ is $(\alpha, K')$-connected. -/
theorem IsAlphaKConnected.mono_K {x₀ : X} {α K K' : ℝ} {S : Set X}
    (h : IsAlphaKConnected x₀ α K S) (hKK' : K ≤ K') :
    IsAlphaKConnected x₀ α K' S := by
  rw [isAlphaKConnected_iff] at h ⊢
  intro x hx y hy
  exact (h x hx y hy).mono_K hKK'

theorem IsAlphaKConnected.isAlphaConnected {x₀ : X} {α K : ℝ} {S : Set X}
    (hK : 0 < K) (h : IsAlphaKConnected x₀ α K S) :
    IsAlphaConnected x₀ α S := by
  rw [isAlphaConnected_iff]
  exact ⟨K, hK, h⟩

private theorem exists_isAlphaKClose_of_chained_union {x₀ : X} {α K : ℝ} {A B : Set X} {a b : X}
    (ha : a ∈ A) (hb : b ∈ B) (hchain : IsAlphaKChained x₀ α K (A ∪ B) a b)
    (hdisj : a ∉ B ∨ 0 ≤ K) :
    ∃ x ∈ A, ∃ y ∈ B, IsAlphaKClose x₀ α K x y := by
  rw [isAlphaKChained_iff] at hchain
  rcases hchain with ⟨-, -, hrel⟩
  have hstep : b ∈ A ∧ b ∉ B ∨ ∃ x ∈ A, ∃ y ∈ B, IsAlphaKClose x₀ α K x y := by
    clear hb
    induction hrel with
    | refl =>
      rcases hdisj with haB | hK
      · exact Or.inl ⟨ha, haB⟩
      · by_cases haB : a ∈ B
        · exact Or.inr ⟨a, ha, a, haB, IsAlphaKClose.refl hK a⟩
        · exact Or.inl ⟨ha, haB⟩
    | @tail u v _ huv ih =>
      rcases ih with ⟨huA, _⟩ | hfound
      · by_cases hvB : v ∈ B
        · exact Or.inr ⟨u, huA, v, hvB, huv.2.2⟩
        · rcases huv.2.1 with hvA | hvB'
          · exact Or.inl ⟨hvA, hvB⟩
          · exact (hvB hvB').elim
      · exact Or.inr hfound
  rcases hstep with ⟨_, hbB⟩ | hfound
  · exact (hbB hb).elim
  · exact hfound

/-- **Remark 4.1 (iii) (`sparse.tex:708–709`)**: if $S = A \cup B$ is $(\alpha, K)$-connected with
$A, B \neq \emptyset$, then there exist $x \in A$ and $y \in B$ that are $(\alpha, K)$-close. -/
theorem exists_isAlphaKClose_of_union {x₀ : X} {α K : ℝ} {A B : Set X} (hK : 0 ≤ K)
    (hconn : IsAlphaKConnected x₀ α K (A ∪ B)) (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, IsAlphaKClose x₀ α K x y := by
  rcases hA with ⟨a, ha⟩
  rcases hB with ⟨b, hb⟩
  rw [isAlphaKConnected_iff] at hconn
  exact exists_isAlphaKClose_of_chained_union ha hb
    (hconn a (Or.inl ha) b (Or.inr hb)) (Or.inr hK)

/-- **Remark 4.1 (iv) (`sparse.tex:710–711`)**: if $A$ and $B$ are $(\alpha, K)$-connected and some
$x \in A$ and $y \in B$ are $(\alpha, K)$-close, then $A \cup B$ is $(\alpha, K)$-connected. -/
theorem IsAlphaKConnected.union_of_isAlphaKClose {x₀ : X} {α K : ℝ} {A B : Set X}
    (hA : IsAlphaKConnected x₀ α K A) (hB : IsAlphaKConnected x₀ α K B)
    {a b : X} (ha : a ∈ A) (hb : b ∈ B) (hab : IsAlphaKClose x₀ α K a b) :
    IsAlphaKConnected x₀ α K (A ∪ B) := by
  rw [isAlphaKConnected_iff] at hA hB ⊢
  have hab_ch : IsAlphaKChained x₀ α K (A ∪ B) a b :=
    hab.isAlphaKChained (Or.inl ha) (Or.inr hb)
  have hto_a : ∀ z ∈ A ∪ B, IsAlphaKChained x₀ α K (A ∪ B) z a := by
    rintro z (hzA | hzB)
    · exact (hA z hzA a ha).mono_set subset_union_left
    · exact ((hB z hzB b hb).mono_set subset_union_right).trans hab_ch.symm
  intro u hu v hv
  exact (hto_a u hu).trans (hto_a v hv).symm

/-! ### Remark 4.2: Monotone Sequences on the Half-Line -/

/-- **Remark 4.2 (`\label{l1}`, `sparse.tex:714–719`)**: the range of a nondecreasing real sequence
$(x_i)_{i=0}^\infty$ is $(\alpha, K)$-connected (relative to $x_0$) if and only if every pair of
consecutive terms $x_i, x_{i+1}$ is $(\alpha, K)$-close. -/
theorem remark_4_2_isAlphaKConnected_range_iff {x : ℕ → ℝ} (hx : Monotone x)
    {α K : ℝ} (hα : 0 ≤ α) (hK : 0 ≤ K) :
    IsAlphaKConnected (x 0) α K (range x) ↔
      ∀ i : ℕ, IsAlphaKClose (x 0) α K (x i) (x (i + 1)) := by
  constructor
  · intro hconn i
    by_cases hlt : x i < x (i + 1)
    · let A : Set ℝ := {y ∈ range x | y ≤ x i}
      let B : Set ℝ := {y ∈ range x | x (i + 1) ≤ y}
      have hAB : range x = A ∪ B := by
        ext y
        simp only [A, B, mem_union, mem_sep_iff]
        refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left And.left⟩
        rcases hy with ⟨j, rfl⟩
        rcases le_or_gt j i with hji | hij
        · exact Or.inl ⟨mem_range_self j, hx hji⟩
        · exact Or.inr ⟨mem_range_self j, hx (Nat.succ_le_of_lt hij)⟩
      have ha : x i ∈ A := ⟨mem_range_self i, le_rfl⟩
      have hb : x (i + 1) ∈ B := ⟨mem_range_self (i + 1), le_rfl⟩
      have hconn' : IsAlphaKConnected (x 0) α K (A ∪ B) := hAB ▸ hconn
      obtain ⟨u, ⟨⟨j, rfl⟩, hux⟩, v, ⟨⟨m, rfl⟩, hvx⟩, huv⟩ :=
        exists_isAlphaKClose_of_union hK hconn' ⟨x i, ha⟩ ⟨x (i + 1), hb⟩
      rw [isAlphaKClose_iff] at huv ⊢
      have hx0j : x 0 ≤ x j := hx (Nat.zero_le j)
      have hx0i : x 0 ≤ x i := hx (Nat.zero_le i)
      have hx0i1 : x 0 ≤ x (i + 1) := hx (Nat.zero_le (i + 1))
      have hx0m : x 0 ≤ x m := le_trans hx0i1 hvx
      have hdist_le : dist (x i) (x (i + 1)) ≤ dist (x j) (x m) := by
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]
        linarith
      have hmin_le :
          min (dist (x j) (x 0)) (dist (x m) (x 0)) ≤
            min (dist (x i) (x 0)) (dist (x (i + 1)) (x 0)) := by
        rw [Real.dist_eq (x j), Real.dist_eq (x m), Real.dist_eq (x i), Real.dist_eq (x (i + 1)),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        exact le_min (le_trans (min_le_left _ _) (by linarith))
          (le_trans (min_le_left _ _) (by linarith))
      have hpow_le :
          (min (dist (x j) (x 0)) (dist (x m) (x 0))) ^ α ≤
            (min (dist (x i) (x 0)) (dist (x (i + 1)) (x 0))) ^ α :=
        Real.rpow_le_rpow (le_min dist_nonneg dist_nonneg) hmin_le hα
      calc
        dist (x i) (x (i + 1)) ≤ dist (x j) (x m) := hdist_le
        _ ≤ K * (min (dist (x j) (x 0)) (dist (x m) (x 0))) ^ α + K := huv
        _ ≤ K * (min (dist (x i) (x 0)) (dist (x (i + 1)) (x 0))) ^ α + K :=
          add_le_add_left (mul_le_mul_of_nonneg_left hpow_le hK) K
    · have heq : x (i + 1) = x i := le_antisymm (not_lt.mp hlt) (hx (Nat.le_succ i))
      rw [heq]
      exact IsAlphaKClose.refl hK (x i)
  · intro hstep
    rw [isAlphaKConnected_iff]
    have h0 : ∀ n : ℕ, IsAlphaKChained (x 0) α K (range x) (x 0) (x n) := by
      intro n
      induction n with
      | zero => exact IsAlphaKChained.refl (mem_range_self 0)
      | succ n ih =>
        exact ih.trans ((hstep n).isAlphaKChained (mem_range_self n) (mem_range_self (n + 1)))
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact (h0 m).symm.trans (h0 n)

/-! ### Lemma 4.3: Excision of Open Balls Around the Basepoint -/

/-- **Remark after Lemma 4.3 (`sparse.tex:738–751, 770–772`)**: if $x, y \in S \setminus B(x_0, R)$
are $(\alpha, K)$-chained in $S$, then they are $(\alpha, 2 K (R^\alpha + 1) + 2 R)$-chained in
$S \setminus B(x_0, R)$. -/
theorem isAlphaKChained_diff_ball_of_isAlphaKChained {x₀ : X} {α K R : ℝ} {S : Set X} {x y : X}
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hx : x ∈ S \ Metric.ball x₀ R) (hy : y ∈ S \ Metric.ball x₀ R)
    (hxy : IsAlphaKChained x₀ α K S x y) :
    IsAlphaKChained x₀ α (2 * K * (R ^ α + 1) + 2 * R) (S \ Metric.ball x₀ R) x y := by
  let K' : ℝ := 2 * K * (R ^ α + 1) + 2 * R
  have hRpow : 0 ≤ R ^ α := Real.rpow_nonneg hR α
  have hKK' : K ≤ K' := by
    dsimp [K']
    nlinarith
  rw [isAlphaKChained_iff] at hxy
  rcases hxy with ⟨-, -, hrel⟩
  have hinv :
      ∃ u ∈ S \ Metric.ball x₀ R,
        IsAlphaKChained x₀ α K' (S \ Metric.ball x₀ R) x u ∧
          (y = u ∨ y ∈ Metric.ball x₀ R ∧ dist u x₀ ≤ K * R ^ α + K + R) := by
    clear hy
    induction hrel with
    | refl =>
      exact ⟨x, hx, IsAlphaKChained.refl hx, Or.inl rfl⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨u, hu, hxu, rfl | ⟨hb_ball, hu_dist⟩⟩
      · by_cases hc_ball : c ∈ Metric.ball x₀ R
        · refine ⟨b, hu, hxu, Or.inr ⟨hc_ball, ?_⟩⟩
          have hcR : dist c x₀ ≤ R := le_of_lt (Metric.mem_ball.mp hc_ball)
          have hmin : min (dist b x₀) (dist c x₀) ≤ R := le_trans (min_le_right _ _) hcR
          have hpow : (min (dist b x₀) (dist c x₀)) ^ α ≤ R ^ α :=
            Real.rpow_le_rpow (le_min dist_nonneg dist_nonneg) hmin hα
          have hbc_dist : dist b c ≤ K * R ^ α + K := by
            calc
              dist b c ≤ K * (min (dist b x₀) (dist c x₀)) ^ α + K :=
                isAlphaKClose_iff.mp hbc.2.2
              _ ≤ K * R ^ α + K := add_le_add_left (mul_le_mul_of_nonneg_left hpow hK) K
          calc
            dist b x₀ ≤ dist b c + dist c x₀ := dist_triangle b c x₀
            _ ≤ K * R ^ α + K + R := by linarith
        · have hc : c ∈ S \ Metric.ball x₀ R := ⟨hbc.2.1, hc_ball⟩
          have hbc' : IsAlphaKClose x₀ α K' b c := hbc.2.2.mono_K hKK'
          exact ⟨c, hc, hxu.trans (hbc'.isAlphaKChained hu hc), Or.inl rfl⟩
      · by_cases hc_ball : c ∈ Metric.ball x₀ R
        · exact ⟨u, hu, hxu, Or.inr ⟨hc_ball, hu_dist⟩⟩
        · have hc : c ∈ S \ Metric.ball x₀ R := ⟨hbc.2.1, hc_ball⟩
          have hbR : dist b x₀ ≤ R := le_of_lt (Metric.mem_ball.mp hb_ball)
          have hmin : min (dist b x₀) (dist c x₀) ≤ R := le_trans (min_le_left _ _) hbR
          have hpow : (min (dist b x₀) (dist c x₀)) ^ α ≤ R ^ α :=
            Real.rpow_le_rpow (le_min dist_nonneg dist_nonneg) hmin hα
          have hbc_dist : dist b c ≤ K * R ^ α + K := by
            calc
              dist b c ≤ K * (min (dist b x₀) (dist c x₀)) ^ α + K :=
                isAlphaKClose_iff.mp hbc.2.2
              _ ≤ K * R ^ α + K := add_le_add_left (mul_le_mul_of_nonneg_left hpow hK) K
          have huc_close : IsAlphaKClose x₀ α K' u c := by
            rw [isAlphaKClose_iff]
            have hK'pow : 0 ≤ K' * (min (dist u x₀) (dist c x₀)) ^ α := by
              have hK'0 : 0 ≤ K' := by dsimp [K']; positivity
              exact mul_nonneg hK'0 (Real.rpow_nonneg (le_min dist_nonneg dist_nonneg) α)
            have huc_dist : dist u c ≤ K' := by
              calc
                dist u c ≤ dist u x₀ + dist x₀ b + dist b c := dist_triangle4 u x₀ b c
                _ = dist u x₀ + dist b x₀ + dist b c := by rw [dist_comm x₀ b]
                _ ≤ (K * R ^ α + K + R) + R + (K * R ^ α + K) := by linarith
                _ = K' := by dsimp [K']; ring
            linarith
          exact ⟨c, hc, hxu.trans (huc_close.isAlphaKChained hu hc), Or.inl rfl⟩
  rcases hinv with ⟨u, _, hxu, rfl | ⟨hy_ball, _⟩⟩
  · exact hxu
  · exact (hy.2 hy_ball).elim

/-- **Lemma 4.3, forward quantitative bound (`sparse.tex:727–728`)**: if $S$ is
$(\alpha, K)$-connected, then $S \setminus B(x_0, R)$ is
$(\alpha, 2 K (R^\alpha + 1) + 2 R)$-connected. -/
theorem lemma_4_3_diff_ball_isAlphaKConnected {x₀ : X} {α K R : ℝ} {S : Set X}
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hR : 0 ≤ R) (hS : IsAlphaKConnected x₀ α K S) :
    IsAlphaKConnected x₀ α (2 * K * (R ^ α + 1) + 2 * R) (S \ Metric.ball x₀ R) := by
  rw [isAlphaKConnected_iff] at hS ⊢
  intro x hx y hy
  exact isAlphaKChained_diff_ball_of_isAlphaKChained hα hK hR hx hy (hS x hx.1 y hy.1)

/-- **Lemma 4.3, reverse quantitative bound (`sparse.tex:728–730, 753–768`)**: if
$S \setminus B(x_0, R)$ is nonempty and $(\alpha, K)$-connected, then $S$ is
$(\alpha, \max\{K, 2 d(S \setminus B(x_0, R), x_0) + 1\})$-connected. -/
theorem lemma_4_3_of_diff_ball_isAlphaKConnected {x₀ : X} {α K R : ℝ} {S : Set X}
    (hK : 0 ≤ K) (hnonempty : (S \ Metric.ball x₀ R).Nonempty)
    (hS : IsAlphaKConnected x₀ α K (S \ Metric.ball x₀ R)) :
    IsAlphaKConnected x₀ α (max K (2 * setDistBase x₀ (S \ Metric.ball x₀ R) + 1)) S := by
  let A : Set X := S \ Metric.ball x₀ R
  let M : ℝ := setDistBase x₀ A
  let K' : ℝ := max K (2 * M + 1)
  have hM_def : M = sInf ((fun z ↦ dist z x₀) '' A) := setDistBase_def x₀ A
  have hbdd : BddBelow ((fun z ↦ dist z x₀) '' A) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact not_lt.mp (Metric.mem_ball.not.mp hz.2)
  have hRM : R ≤ M := by
    rw [hM_def]
    refine le_csInf (hnonempty.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact not_lt.mp (Metric.mem_ball.not.mp hz.2)
  have hex : ∃ y₀ ∈ A, dist y₀ x₀ < M + 1 := by
    have hlt : sInf ((fun z ↦ dist z x₀) '' A) < M + 1 := by
      rw [← hM_def]
      linarith
    obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_lt⟩ := (csInf_lt_iff hbdd (hnonempty.image _)).mp hlt
    exact ⟨y₀, hy₀, hy₀_lt⟩
  obtain ⟨y₀, hy₀, hy₀_dist⟩ := hex
  rw [isAlphaKConnected_iff] at hS ⊢
  have hto_y0 : ∀ x ∈ S, IsAlphaKChained x₀ α K' S x y₀ := by
    intro x hx
    by_cases hx_ball : x ∈ Metric.ball x₀ R
    · have hxR : dist x x₀ < R := Metric.mem_ball.mp hx_ball
      have hclose : IsAlphaKClose x₀ α K' x y₀ := by
        rw [isAlphaKClose_iff]
        have hK'pow : 0 ≤ K' * (min (dist x x₀) (dist y₀ x₀)) ^ α :=
          mul_nonneg (le_trans hK (le_max_left _ _))
            (Real.rpow_nonneg (le_min dist_nonneg dist_nonneg) α)
        have hdist : dist x y₀ ≤ K' := by
          calc
            dist x y₀ ≤ dist x x₀ + dist x₀ y₀ := dist_triangle x x₀ y₀
            _ = dist x x₀ + dist y₀ x₀ := by rw [dist_comm x₀ y₀]
            _ ≤ M + (M + 1) := by linarith
            _ = 2 * M + 1 := by ring
            _ ≤ K' := le_max_right K (2 * M + 1)
        linarith
      exact hclose.isAlphaKChained hx hy₀.1
    · have hxA : x ∈ A := ⟨hx, hx_ball⟩
      exact ((hS x hxA y₀ hy₀).mono_K (le_max_left K (2 * M + 1))).mono_set sdiff_subset
  intro x hx y hy
  exact (hto_y0 x hx).trans (hto_y0 y hy).symm

/-- **Lemma 4.3, qualitative equivalence (`sparse.tex:724–725`)**: for any $R > 0$, a subset
$S \subseteq X$ is $\alpha$-connected if and only if $S \setminus B(x_0, R)$ is
$\alpha$-connected. -/
theorem lemma_4_3_isAlphaConnected_iff_diff_ball {x₀ : X} {α R : ℝ} {S : Set X}
    (hα : 0 ≤ α) (hR : 0 < R) :
    IsAlphaConnected x₀ α S ↔ IsAlphaConnected x₀ α (S \ Metric.ball x₀ R) := by
  rw [isAlphaConnected_iff, isAlphaConnected_iff]
  constructor
  · rintro ⟨K, hK, hS⟩
    have hRpow : 0 ≤ R ^ α := Real.rpow_nonneg hR.le α
    refine ⟨2 * K * (R ^ α + 1) + 2 * R, by positivity,
      lemma_4_3_diff_ball_isAlphaKConnected hα hK.le hR.le hS⟩
  · rintro ⟨K, hK, hS⟩
    by_cases hne : (S \ Metric.ball x₀ R).Nonempty
    · refine ⟨max K (2 * setDistBase x₀ (S \ Metric.ball x₀ R) + 1),
        lt_of_lt_of_le hK (le_max_left _ _),
        lemma_4_3_of_diff_ball_isAlphaKConnected hK.le hne hS⟩
    · refine ⟨2 * R, by positivity, ?_⟩
      rw [isAlphaKConnected_iff]
      intro x hx y hy
      have hx_ball : x ∈ Metric.ball x₀ R := by
        by_contra hx_not
        exact hne ⟨x, hx, hx_not⟩
      have hy_ball : y ∈ Metric.ball x₀ R := by
        by_contra hy_not
        exact hne ⟨y, hy, hy_not⟩
      have hclose : IsAlphaKClose x₀ α (2 * R) x y := by
        rw [isAlphaKClose_iff]
        have hxR : dist x x₀ < R := Metric.mem_ball.mp hx_ball
        have hyR : dist y x₀ < R := Metric.mem_ball.mp hy_ball
        have hpow : 0 ≤ (2 * R) * (min (dist x x₀) (dist y x₀)) ^ α :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (le_min dist_nonneg dist_nonneg) α)
        have hxy : dist x y ≤ 2 * R := by
          calc
            dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
            _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
            _ ≤ 2 * R := by linarith
        linarith
      exact hclose.isAlphaKChained hx hy

/-! ### Proposition 4.4: Quasi-Isometry Invariance of $\alpha$-Connectedness -/

private theorem isAlphaKClose_image_outside_ball {x₀ : X} {y₀ : Y} {α K C : ℝ}
    {φ : X → Y} {u v : X}
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hC : 0 < C)
    (hφ_upper : ∀ x y, dist (φ x) (φ y) ≤ C * dist x y + C)
    (hφ_base : ∀ x, dist x x₀ ≤ C * dist (φ x) y₀ + C)
    (hu : u ∉ Metric.ball x₀ (2 * C)) (hv : v ∉ Metric.ball x₀ (2 * C))
    (huv : IsAlphaKClose x₀ α K u v) :
    IsAlphaKClose y₀ α (max (C * (K + 1)) (2 ^ α * C ^ (1 + α) * K)) (φ u) (φ v) := by
  rw [isAlphaKClose_iff] at huv ⊢
  set K' : ℝ := max (C * (K + 1)) (2 ^ α * C ^ (1 + α) * K)
  set m : ℝ := min (dist u x₀) (dist v x₀)
  set m' : ℝ := min (dist (φ u) y₀) (dist (φ v) y₀)
  have hm : 0 ≤ m := le_min dist_nonneg dist_nonneg
  have hm' : 0 ≤ m' := le_min dist_nonneg dist_nonneg
  have hu2C : 2 * C ≤ dist u x₀ := not_lt.mp (Metric.mem_ball.not.mp hu)
  have hv2C : 2 * C ≤ dist v x₀ := not_lt.mp (Metric.mem_ball.not.mp hv)
  have hu1 : 1 ≤ dist (φ u) y₀ := by
    have h1 := hφ_base u
    have h2 : C * 1 ≤ C * dist (φ u) y₀ := by linarith
    exact le_of_mul_le_mul_left h2 hC
  have hv1 : 1 ≤ dist (φ v) y₀ := by
    have h1 := hφ_base v
    have h2 : C * 1 ≤ C * dist (φ v) y₀ := by linarith
    exact le_of_mul_le_mul_left h2 hC
  have hm'1 : 1 ≤ m' := le_min hu1 hv1
  have hmm' : m ≤ (2 * C) * m' := by
    have h1 : m ≤ C * m' + C := by
      rcases le_total (dist (φ u) y₀) (dist (φ v) y₀) with hle | hle
      · have hm'_eq : m' = dist (φ u) y₀ := min_eq_left hle
        rw [hm'_eq]
        exact (min_le_left _ _).trans (hφ_base u)
      · have hm'_eq : m' = dist (φ v) y₀ := min_eq_right hle
        rw [hm'_eq]
        exact (min_le_right _ _).trans (hφ_base v)
    have h2 : C * 1 ≤ C * m' := mul_le_mul_of_nonneg_left hm'1 hC.le
    linarith
  have hpow : m ^ α ≤ 2 ^ α * C ^ α * m' ^ α := by
    have h1 : m ^ α ≤ ((2 * C) * m') ^ α := Real.rpow_le_rpow hm hmm' hα
    rw [Real.mul_rpow (by positivity) hm', Real.mul_rpow zero_le_two hC.le] at h1
    exact h1
  have hCpow : C * C ^ α = C ^ (1 + α) := by
    rw [Real.rpow_add hC, Real.rpow_one]
  have hCK : 0 ≤ C * K := mul_nonneg hC.le hK
  have hmul : C * K * m ^ α ≤ (2 ^ α * C ^ (1 + α) * K) * m' ^ α := by
    calc
      C * K * m ^ α ≤ C * K * (2 ^ α * C ^ α * m' ^ α) :=
        mul_le_mul_of_nonneg_left hpow hCK
      _ = 2 ^ α * (C * C ^ α) * K * m' ^ α := by ring
      _ = (2 ^ α * C ^ (1 + α) * K) * m' ^ α := by rw [hCpow]
  have hK'1 : C * (K + 1) ≤ K' := le_max_left _ _
  have hK'2 : (2 ^ α * C ^ (1 + α) * K) * m' ^ α ≤ K' * m' ^ α :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hm' α)
  have hupper : dist (φ u) (φ v) ≤ C * (K * m ^ α + K) + C := by
    have h1 := hφ_upper u v
    have h2 : C * dist u v ≤ C * (K * m ^ α + K) := mul_le_mul_of_nonneg_left huv hC.le
    linarith
  linarith

/-- **Proposition 4.4, quantitative bound outside $B(x_0, 2C)$ (`\label{aconninvariance}`,
`sparse.tex:778–780, 801–820`)**: if $\varphi : (X, x_0) \to (Y, y_0)$ satisfies the
quasi-isometry bounds $d(\varphi(x), \varphi(y)) \le C d(x, y) + C$ and
$d(x, y) \le C d(\varphi(x), \varphi(y)) + C$ with $\varphi(x_0) = y_0$ ($C > 0$), and
$S \subseteq X \setminus B(x_0, 2C)$ is $(\alpha, K)$-connected, then $\varphi(S)$ is
$(\alpha, \max\{C(K+1), 2^\alpha C^{1+\alpha} K\})$-connected relative to $y_0$. -/
theorem proposition_4_4_quantitative_outside_ball {x₀ : X} {y₀ : Y} {α K C : ℝ}
    {φ : X → Y} {S : Set X}
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hC : 0 < C)
    (hφ_upper : ∀ x y, dist (φ x) (φ y) ≤ C * dist x y + C)
    (hφ_lower : ∀ x y, dist x y ≤ C * dist (φ x) (φ y) + C)
    (hbase : φ x₀ = y₀)
    (hS_out : S ⊆ (Metric.ball x₀ (2 * C))ᶜ)
    (hS : IsAlphaKConnected x₀ α K S) :
    IsAlphaKConnected y₀ α (max (C * (K + 1)) (2 ^ α * C ^ (1 + α) * K)) (φ '' S) := by
  have hφ_base : ∀ x, dist x x₀ ≤ C * dist (φ x) y₀ + C := by
    intro x
    simpa [hbase] using hφ_lower x x₀
  rw [isAlphaKConnected_iff] at hS ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hxy := hS x hx y hy
  rw [isAlphaKChained_iff] at hxy ⊢
  rcases hxy with ⟨-, -, hrel⟩
  refine ⟨mem_image_of_mem φ hx, mem_image_of_mem φ hy, ?_⟩
  clear hx hy
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact ih.tail ⟨mem_image_of_mem φ hbc.1, mem_image_of_mem φ hbc.2.1,
      isAlphaKClose_image_outside_ball hα hK hC hφ_upper hφ_base
        (hS_out hbc.1) (hS_out hbc.2.1) hbc.2.2⟩

private theorem isAlphaKClose_image_global {x₀ : X} {y₀ : Y} {α K C : ℝ}
    {φ : X → Y} {u v : X}
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hC : 0 < C)
    (hφ_upper : ∀ x y, dist (φ x) (φ y) ≤ C * dist x y + C)
    (hφ_base : ∀ x, dist x x₀ ≤ C * dist (φ x) y₀ + C)
    (huv : IsAlphaKClose x₀ α K u v) :
    IsAlphaKClose y₀ α (2 ^ α * C ^ (1 + α) * K + C * (K + 1)) (φ u) (φ v) := by
  rw [isAlphaKClose_iff] at huv ⊢
  set K' : ℝ := 2 ^ α * C ^ (1 + α) * K + C * (K + 1)
  set m : ℝ := min (dist u x₀) (dist v x₀)
  set m' : ℝ := min (dist (φ u) y₀) (dist (φ v) y₀)
  have hm : 0 ≤ m := le_min dist_nonneg dist_nonneg
  have hm' : 0 ≤ m' := le_min dist_nonneg dist_nonneg
  have hmm' : m ≤ C * m' + C := by
    rcases le_total (dist (φ u) y₀) (dist (φ v) y₀) with hle | hle
    · have hm'_eq : m' = dist (φ u) y₀ := min_eq_left hle
      rw [hm'_eq]
      exact (min_le_left _ _).trans (hφ_base u)
    · have hm'_eq : m' = dist (φ v) y₀ := min_eq_right hle
      rw [hm'_eq]
      exact (min_le_right _ _).trans (hφ_base v)
  have hpow : m ^ α ≤ 2 ^ α * C ^ α * m' ^ α + 2 ^ α * C ^ α := by
    have h2C_pow : (2 * C) ^ α = 2 ^ α * C ^ α := Real.mul_rpow zero_le_two hC.le
    rcases le_total m' 1 with hm'1 | hm'1
    · have h1 : m ≤ 2 * C := by
        have : C * m' ≤ C * 1 := mul_le_mul_of_nonneg_left hm'1 hC.le
        linarith
      have h2 : m ^ α ≤ (2 * C) ^ α := Real.rpow_le_rpow hm h1 hα
      rw [h2C_pow] at h2
      have h3 : 0 ≤ 2 ^ α * C ^ α * m' ^ α := by positivity
      linarith
    · have h1 : m ≤ (2 * C) * m' := by
        have : C * 1 ≤ C * m' := mul_le_mul_of_nonneg_left hm'1 hC.le
        linarith
      have h2 : m ^ α ≤ ((2 * C) * m') ^ α := Real.rpow_le_rpow hm h1 hα
      rw [Real.mul_rpow (by positivity) hm', h2C_pow] at h2
      have h3 : 0 ≤ 2 ^ α * C ^ α := by positivity
      linarith
  have hCpow : C * C ^ α = C ^ (1 + α) := by
    rw [Real.rpow_add hC, Real.rpow_one]
  have hCK : 0 ≤ C * K := mul_nonneg hC.le hK
  have hmul :
      C * K * m ^ α ≤ (2 ^ α * C ^ (1 + α) * K) * m' ^ α + 2 ^ α * C ^ (1 + α) * K := by
    calc
      C * K * m ^ α ≤ C * K * (2 ^ α * C ^ α * m' ^ α + 2 ^ α * C ^ α) :=
        mul_le_mul_of_nonneg_left hpow hCK
      _ = 2 ^ α * (C * C ^ α) * K * m' ^ α + 2 ^ α * (C * C ^ α) * K := by ring
      _ = (2 ^ α * C ^ (1 + α) * K) * m' ^ α + 2 ^ α * C ^ (1 + α) * K := by rw [hCpow]
  have hupper : dist (φ u) (φ v) ≤ C * (K * m ^ α + K) + C := by
    have h1 := hφ_upper u v
    have h2 : C * dist u v ≤ C * (K * m ^ α + K) := mul_le_mul_of_nonneg_left huv hC.le
    linarith
  have hextra : 0 ≤ (C * (K + 1)) * m' ^ α :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hm' α)
  dsimp [K']
  linarith

/-- **Proposition 4.4, global quantitative bound (`\label{aconninvariance}`,
`sparse.tex:774–820`)**: for any subset $S \subseteq X$ (including subsets containing points inside
$B(x_0, 2C)$), if $\varphi : X \to Y$ satisfies $d(\varphi(x), \varphi(y)) \le C d(x, y) + C$ and
$d(x, x_0) \le C d(\varphi(x), y_0) + C$ ($C > 0$) and $S$ is $(\alpha, K)$-connected relative to
$x_0$, then $\varphi(S)$ is $(\alpha, 2^\alpha C^{1+\alpha} K + C(K+1))$-connected relative to
$y_0$. -/
theorem proposition_4_4_quantitative_global {x₀ : X} {y₀ : Y} {α K C : ℝ}
    {φ : X → Y} {S : Set X}
    (hα : 0 ≤ α) (hK : 0 ≤ K) (hC : 0 < C)
    (hφ_upper : ∀ x y, dist (φ x) (φ y) ≤ C * dist x y + C)
    (hφ_base : ∀ x, dist x x₀ ≤ C * dist (φ x) y₀ + C)
    (hS : IsAlphaKConnected x₀ α K S) :
    IsAlphaKConnected y₀ α (2 ^ α * C ^ (1 + α) * K + C * (K + 1)) (φ '' S) := by
  rw [isAlphaKConnected_iff] at hS ⊢
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hxy := hS x hx y hy
  rw [isAlphaKChained_iff] at hxy ⊢
  rcases hxy with ⟨-, -, hrel⟩
  refine ⟨mem_image_of_mem φ hx, mem_image_of_mem φ hy, ?_⟩
  clear hx hy
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact ih.tail ⟨mem_image_of_mem φ hbc.1, mem_image_of_mem φ hbc.2.1,
      isAlphaKClose_image_global hα hK hC hφ_upper hφ_base hbc.2.2⟩

/-- **Proposition 4.4, qualitative invariance (`\label{aconninvariance}`, `sparse.tex:774–778`)**:
any quasi-isometric embedding (and in particular any quasi-isometry) $\varphi : (X, x_0) \to
(Y, y_0)$ maps an $\alpha$-connected subset $S \subseteq X$ to an $\alpha$-connected subset
$\varphi(S) \subseteq Y$. -/
theorem proposition_4_4_isAlphaConnected_image {x₀ : X} {y₀ : Y} {α L A : ℝ}
    {φ : X → Y} {S : Set X}
    (hα : 0 ≤ α) (hφ : Metric.IsQuasiIsometricEmbedding L A φ)
    (hS : IsAlphaConnected x₀ α S) :
    IsAlphaConnected y₀ α (φ '' S) := by
  rcases Metric.isQuasiIsometricEmbedding_iff.mp hφ with ⟨hL, hA, hdist⟩
  rw [isAlphaConnected_iff] at hS ⊢
  rcases hS with ⟨K, hK, hSK⟩
  set C : ℝ := L * (dist (φ x₀) y₀ + A) + L
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hC : 0 < C := by
    have : 0 ≤ L * (dist (φ x₀) y₀ + A) := mul_nonneg hLpos.le (add_nonneg dist_nonneg hA)
    linarith
  have hLC : L ≤ C := by
    have : 0 ≤ L * (dist (φ x₀) y₀ + A) := mul_nonneg hLpos.le (add_nonneg dist_nonneg hA)
    linarith
  have hAC : A ≤ C := by
    have h1 : 1 * A ≤ L * A := mul_le_mul_of_nonneg_right hL hA
    have h2 : 0 ≤ L * dist (φ x₀) y₀ := mul_nonneg hLpos.le dist_nonneg
    linarith
  have hφ_upper : ∀ x y, dist (φ x) (φ y) ≤ C * dist x y + C := by
    intro x y
    have h1 := (hdist x y).2
    have h2 : L * dist x y ≤ C * dist x y := mul_le_mul_of_nonneg_right hLC dist_nonneg
    linarith
  have hφ_base : ∀ x, dist x x₀ ≤ C * dist (φ x) y₀ + C := by
    intro x
    have h1 : L⁻¹ * dist x x₀ ≤ dist (φ x) (φ x₀) + A :=
      sub_le_iff_le_add.mp (hdist x x₀).1
    have h2 : L * (L⁻¹ * dist x x₀) ≤ L * (dist (φ x) (φ x₀) + A) :=
      mul_le_mul_of_nonneg_left h1 hLpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul] at h2
    have h3 : dist (φ x) (φ x₀) ≤ dist (φ x) y₀ + dist (φ x₀) y₀ := by
      simpa [dist_comm y₀ (φ x₀)] using dist_triangle (φ x) y₀ (φ x₀)
    have h4 : L * (dist (φ x) (φ x₀) + A) ≤ L * (dist (φ x) y₀ + dist (φ x₀) y₀ + A) :=
      mul_le_mul_of_nonneg_left (by linarith) hLpos.le
    have h5 : L * dist (φ x) y₀ ≤ C * dist (φ x) y₀ :=
      mul_le_mul_of_nonneg_right hLC dist_nonneg
    linarith
  refine ⟨2 ^ α * C ^ (1 + α) * K + C * (K + 1), by positivity,
    proposition_4_4_quantitative_global hα hK.le hC hφ_upper hφ_base hSK⟩

/-- **Errata counterexample for the unshifted formula at the basepoint (`sparse.tex:779, 852`)**:
on $X = \mathbb{R}$, the two-point set $S = \{0, 1\}$ is $(1, 1)$-connected relative to $x_0 = 0$,
but for $y_0 = x_0 = 0$ (where $C = d(x_0, y_0) = 0$) the literal unshifted constant
$K' = \max\{C(K+1), 2^\alpha C^{1+\alpha} K\}$ from Corollary 4.6 equals $0$, and $S$ is not
$(1, K')$-connected. Likewise, for $x_0 = 0, y_0 = 1/2$ ($C = d(x_0, y_0) = 1/2 > 0$) and
$S = \{1/2, 7/2\}$ (which contains $y_0$ and so is not restricted to $X \setminus B(x_0, 2C)$),
$S$ is $(1, 2)$-connected relative to $x_0$ but not $(1, K')$-connected relative to $y_0$. -/
theorem not_proposition_4_4_unshifted_formula_at_basepoint :
    IsAlphaKConnected (0 : ℝ) 1 1 ({0, 1} : Set ℝ) ∧
      ¬IsAlphaKConnected (0 : ℝ) 1
        (max (dist (0 : ℝ) 0 * (1 + 1)) (2 ^ (1 : ℝ) * dist (0 : ℝ) 0 ^ (1 + (1 : ℝ)) * 1))
        ({0, 1} : Set ℝ) := by
  constructor
  · have hclose : IsAlphaKClose (0 : ℝ) 1 1 (0 : ℝ) 1 := by
      rw [isAlphaKClose_iff]
      norm_num
    have h0 : IsAlphaKConnected (0 : ℝ) 1 1 ({(0 : ℝ)} : Set ℝ) := by
      rw [isAlphaKConnected_iff]
      rintro _ rfl _ rfl
      exact IsAlphaKChained.refl (mem_singleton 0)
    have h1 : IsAlphaKConnected (0 : ℝ) 1 1 ({(1 : ℝ)} : Set ℝ) := by
      rw [isAlphaKConnected_iff]
      rintro _ rfl _ rfl
      exact IsAlphaKChained.refl (mem_singleton 1)
    have hpair : ({0, 1} : Set ℝ) = {0} ∪ {1} := by
      ext x
      simp [or_comm]
    rw [hpair]
    exact h0.union_of_isAlphaKClose h1 (mem_singleton 0) (mem_singleton 1) hclose
  · intro hconn
    have hK' :
        max (dist (0 : ℝ) 0 * (1 + 1))
          (2 ^ (1 : ℝ) * dist (0 : ℝ) 0 ^ (1 + (1 : ℝ)) * 1) = 0 := by
      norm_num
    rw [hK', isAlphaKConnected_iff] at hconn
    have hch := hconn 0 (by simp) 1 (by simp)
    rw [isAlphaKChained_iff] at hch
    rcases hch with ⟨-, -, hrel⟩
    have hzero : ∀ z : ℝ,
        Relation.ReflTransGen
          (fun a b ↦ a ∈ ({0, 1} : Set ℝ) ∧ b ∈ ({0, 1} : Set ℝ) ∧ IsAlphaKClose (0 : ℝ) 1 0 a b)
          0 z → z = 0 := by
      intro z hz
      induction hz with
      | refl => rfl
      | @tail b c _ hbc ih =>
        have hbc0 : dist b c ≤ 0 := by
          have h := isAlphaKClose_iff.mp hbc.2.2
          linarith
        exact (dist_le_zero.mp hbc0).symm.trans ih
    have heq : (1 : ℝ) = 0 := hzero 1 hrel
    norm_num at heq

/-- **Errata counterexample for Corollary 4.6 with positive $C = d(x_0, y_0)$ (`sparse.tex:852`)**:
on $X = \mathbb{R}$, take $x_0 = 0$, $y_0 = 1/2$ (so $C = d(x_0, y_0) = 1/2 > 0$), $\alpha = 1$,
$K = 2$, and $S = \{1/2, 7/2\}$ (which intersects $B(x_0, 2 C)$). Then $S$ is $(1, 2)$-connected
relative to $x_0$, whereas the literal formula $K' = \max\{C(K+1), 2^\alpha C^{1+\alpha} K\}$ gives
$3 / 2$ and $S$ is not $(1, K')$-connected relative to $y_0$. -/
theorem not_corollary_4_6_unshifted_formula_of_pos_dist :
    0 < dist (0 : ℝ) (1 / 2) ∧
      IsAlphaKConnected (0 : ℝ) 1 2 ({1 / 2, 7 / 2} : Set ℝ) ∧
      ¬IsAlphaKConnected (1 / 2 : ℝ) 1
        (max (dist (0 : ℝ) (1 / 2) * (2 + 1))
          (2 ^ (1 : ℝ) * dist (0 : ℝ) (1 / 2) ^ (1 + (1 : ℝ)) * 2))
        ({1 / 2, 7 / 2} : Set ℝ) := by
  have hclose : IsAlphaKClose (0 : ℝ) 1 2 (1 / 2) (7 / 2) := by
    rw [isAlphaKClose_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    norm_num
  refine ⟨by rw [Real.dist_eq]; norm_num, ?_, ?_⟩
  · rw [isAlphaKConnected_iff]
    intro x hx y hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact IsAlphaKChained.refl (by simp)
      · rw [mem_singleton_iff] at hy
        rw [hy]
        exact hclose.isAlphaKChained (by simp) (by simp)
    · rw [mem_singleton_iff] at hx
      rw [hx]
      rcases hy with rfl | hy
      · exact hclose.symm.isAlphaKChained (by simp) (by simp)
      · rw [mem_singleton_iff] at hy
        rw [hy]
        exact IsAlphaKChained.refl (by simp)
  · intro hconn
    have hdist : dist (0 : ℝ) (1 / 2) = 1 / 2 := by
      rw [Real.dist_eq]
      norm_num
    have hK' :
        max (dist (0 : ℝ) (1 / 2) * (2 + 1))
          (2 ^ (1 : ℝ) * dist (0 : ℝ) (1 / 2) ^ (1 + (1 : ℝ)) * 2) = 3 / 2 := by
      rw [hdist]
      norm_num
    rw [hK', isAlphaKConnected_iff] at hconn
    have hch := hconn (1 / 2) (by simp) (7 / 2) (by simp)
    rw [isAlphaKChained_iff] at hch
    rcases hch with ⟨-, -, hrel⟩
    have hhalf : ∀ z : ℝ,
        Relation.ReflTransGen
          (fun a b ↦ a ∈ ({1 / 2, 7 / 2} : Set ℝ) ∧
            b ∈ ({1 / 2, 7 / 2} : Set ℝ) ∧ IsAlphaKClose (1 / 2 : ℝ) 1 (3 / 2) a b)
          (1 / 2) z → z = 1 / 2 := by
      intro z hz
      induction hz with
      | refl => rfl
      | @tail b c _ hbc ih =>
        have hc := hbc.2.1
        simp only [mem_insert_iff, mem_singleton_iff] at hc
        rcases hc with rfl | rfl
        · rfl
        · exfalso
          have hcl := hbc.2.2
          rw [ih, isAlphaKClose_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq] at hcl
          norm_num at hcl
    have heq : (7 / 2 : ℝ) = 1 / 2 := hhalf (7 / 2) hrel
    norm_num at heq

/-! ### Corollary 4.6: Basepoint Invariance of $\alpha$-Connectedness -/

/-- **Corollary 4.6 (`sparse.tex:846–859`)**: $\alpha$-connectedness of a subset $S \subseteq X$ is
independent of the choice of basepoint $x_0, y_0 \in X$, and away from $B(x_0, 2C)$ (for any
$C \ge \max(1, d(x_0, y_0))$) $(\alpha, K)$-connectedness relative to $x_0$ implies
$(\alpha, \max\{C(K+1), 2^\alpha C^{1+\alpha} K\})$-connectedness relative to $y_0$. -/
theorem corollary_4_6_basepoint_invariance {α : ℝ} (hα : 0 ≤ α) (x₀ y₀ : X) (S : Set X) :
    (IsAlphaConnected x₀ α S ↔ IsAlphaConnected y₀ α S) ∧
      ∀ {K C : ℝ}, 0 ≤ K → 1 ≤ C → dist x₀ y₀ ≤ C → S ⊆ (Metric.ball x₀ (2 * C))ᶜ →
        IsAlphaKConnected x₀ α K S →
          IsAlphaKConnected y₀ α (max (C * (K + 1)) (2 ^ α * C ^ (1 + α) * K)) S := by
  have hId : Metric.IsQuasiIsometricEmbedding 1 0 (id : X → X) := by
    rw [Metric.isQuasiIsometricEmbedding_iff]
    refine ⟨le_rfl, le_rfl, fun u v ↦ ?_⟩
    simp
  refine ⟨⟨fun h ↦ by simpa only [image_id] using proposition_4_4_isAlphaConnected_image hα hId h,
    fun h ↦ by simpa only [image_id] using proposition_4_4_isAlphaConnected_image hα hId h⟩, ?_⟩
  intro K C hK hC1 hdist hS_out hS
  have hC : 0 < C := zero_lt_one.trans_le hC1
  have hupper : ∀ x y : X, dist x y ≤ C * dist x y + C := by
    intro x y
    have : 1 * dist x y ≤ C * dist x y := mul_le_mul_of_nonneg_right hC1 dist_nonneg
    linarith
  have hbase : ∀ x : X, dist x x₀ ≤ C * dist x y₀ + C := by
    intro x
    have h1 : dist x x₀ ≤ dist x y₀ + dist x₀ y₀ := by
      simpa [dist_comm y₀ x₀] using dist_triangle x y₀ x₀
    have h2 : 1 * dist x y₀ ≤ C * dist x y₀ := mul_le_mul_of_nonneg_right hC1 dist_nonneg
    linarith
  rw [isAlphaKConnected_iff] at hS ⊢
  intro x hx y hy
  have hxy := hS x hx y hy
  rw [isAlphaKChained_iff] at hxy ⊢
  rcases hxy with ⟨-, -, hrel⟩
  refine ⟨hx, hy, ?_⟩
  clear hx hy
  induction hrel with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    exact ih.tail ⟨hbc.1, hbc.2.1,
      isAlphaKClose_image_outside_ball (φ := id) hα hK hC hupper hbase
        (hS_out hbc.1) (hS_out hbc.2.1) hbc.2.2⟩

/-! ### Example 4.5: A $1$-Lipschitz Image of a $(1/2)$-Connected Set Need Not Be
$(1/2)$-Connected -/

/-- The set $\{i^2 : i \in \mathbb{N}\} \subset \mathbb{R}$ from Example 4.5 (`\label{exlip}`,
`sparse.tex:830`). -/
def squaresSet : Set ℝ :=
  range fun i : ℕ ↦ ((i : ℝ) ^ 2)

theorem squaresSet_def :
    squaresSet = range fun i : ℕ ↦ ((i : ℝ) ^ 2) := by
  rfl

/-- **Example 4.5, $(1/2)$-connectedness of $\{i^2 : i \in \mathbb{N}\}$ (`\label{exlip}`,
`sparse.tex:830`)**: `squaresSet` is $(1/2, 2)$-connected, and hence $(1/2)$-connected, relative to
$0$. -/
theorem isAlphaConnected_squaresSet :
    IsAlphaConnected (0 : ℝ) (1 / 2) squaresSet := by
  have hmono : Monotone (fun i : ℕ ↦ ((i : ℝ) ^ 2)) := by
    intro i j hij
    have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hconn : IsAlphaKConnected (0 : ℝ) (1 / 2) 2 squaresSet := by
    have h0 : (((0 : ℕ) : ℝ) ^ 2) = 0 := by norm_num
    rw [squaresSet_def, ← h0,
      remark_4_2_isAlphaKConnected_range_iff hmono (by norm_num) (by norm_num)]
    intro i
    rw [isAlphaKClose_iff, h0]
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hle : ((i : ℝ) ^ 2) ≤ (((i + 1 : ℕ) : ℝ) ^ 2) := hmono (Nat.le_succ i)
    have hd1 : dist ((i : ℝ) ^ 2) 0 = (i : ℝ) ^ 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    have hd2 : dist (((i + 1 : ℕ) : ℝ) ^ 2) 0 = ((i + 1 : ℕ) : ℝ) ^ 2 := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
    have hd12 : dist ((i : ℝ) ^ 2) (((i + 1 : ℕ) : ℝ) ^ 2) = 2 * (i : ℝ) + 1 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      push_cast
      ring
    have hpow : ((i : ℝ) ^ 2) ^ (1 / 2 : ℝ) = (i : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hi0]
    rw [hd1, hd2, min_eq_left hle, hd12, hpow]
    linarith
  exact hconn.isAlphaConnected (by norm_num)

private noncomputable def example45Seq : ℕ → ℝ
  | 0 => 0
  | i + 1 =>
    let y := example45Seq i
    let d := ((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2
    if (y + 1) * y ^ (1 / 2 : ℝ) + (y + 1) < d then y + d else y

private theorem example45Seq_step (i : ℕ) :
    0 ≤ example45Seq (i + 1) - example45Seq i ∧
      example45Seq (i + 1) - example45Seq i ≤ ((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
  have hd : 0 ≤ ((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    push_cast
    linarith
  dsimp [example45Seq]
  split_ifs
  · constructor <;> linarith
  · constructor <;> linarith

private theorem example45Seq_mono : Monotone example45Seq :=
  monotone_nat_of_le_succ fun i ↦ sub_nonneg.mp (example45Seq_step i).1

private theorem example45Seq_nonneg (i : ℕ) : 0 ≤ example45Seq i := by
  simpa [example45Seq] using example45Seq_mono (Nat.zero_le i)

private theorem example45Seq_sub_le_sq_sub {i j : ℕ} (hij : i ≤ j) :
    example45Seq j - example45Seq i ≤ (j : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
  induction j, hij using Nat.le_induction with
  | base => linarith
  | succ k _ ih =>
    have hk := (example45Seq_step k).2
    linarith

private theorem dist_example45Seq_le (i j : ℕ) :
    dist (example45Seq i) (example45Seq j) ≤ dist ((i : ℝ) ^ 2) ((j : ℝ) ^ 2) := by
  have hsq : Monotone (fun n : ℕ ↦ ((n : ℝ) ^ 2)) := by
    intro a b hab
    have hab' : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    nlinarith [Nat.cast_nonneg (α := ℝ) a]
  rcases le_total i j with hij | hji
  · rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (example45Seq i), abs_sub_comm ((i : ℝ) ^ 2),
      abs_of_nonneg (sub_nonneg.mpr (example45Seq_mono hij)),
      abs_of_nonneg (sub_nonneg.mpr (hsq hij))]
    exact example45Seq_sub_le_sq_sub hij
  · rw [Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr (example45Seq_mono hji)),
      abs_of_nonneg (sub_nonneg.mpr (hsq hji))]
    exact example45Seq_sub_le_sq_sub hji

private noncomputable def example45Map (x : ℝ) : ℝ :=
  ⨅ i : ℕ, (example45Seq i + dist x ((i : ℝ) ^ 2))

private theorem example45Map_bddBelow (x : ℝ) :
    BddBelow (range fun i : ℕ ↦ example45Seq i + dist x ((i : ℝ) ^ 2)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact add_nonneg (example45Seq_nonneg i) dist_nonneg

private theorem example45Map_sq (j : ℕ) :
    example45Map ((j : ℝ) ^ 2) = example45Seq j := by
  apply le_antisymm
  · have h := ciInf_le (example45Map_bddBelow ((j : ℝ) ^ 2)) j
    simpa [example45Map] using h
  · refine le_ciInf fun i ↦ ?_
    have h := dist_example45Seq_le j i
    rw [Real.dist_eq] at h
    have h2 : example45Seq j - example45Seq i ≤ dist ((j : ℝ) ^ 2) ((i : ℝ) ^ 2) :=
      (le_abs_self _).trans h
    linarith

private theorem lipschitzWith_example45Map : LipschitzWith 1 example45Map := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · have h : example45Map y - dist x y ≤ example45Map x := by
      refine le_ciInf fun i ↦ ?_
      have hi : example45Map y ≤ example45Seq i + dist y ((i : ℝ) ^ 2) :=
        ciInf_le (example45Map_bddBelow y) i
      have htri : dist y ((i : ℝ) ^ 2) ≤ dist x y + dist x ((i : ℝ) ^ 2) := by
        simpa [dist_comm y x] using dist_triangle y x ((i : ℝ) ^ 2)
      linarith
    linarith
  · have h : example45Map x - dist x y ≤ example45Map y := by
      refine le_ciInf fun i ↦ ?_
      have hi : example45Map x ≤ example45Seq i + dist x ((i : ℝ) ^ 2) :=
        ciInf_le (example45Map_bddBelow x) i
      have htri : dist x ((i : ℝ) ^ 2) ≤ dist x y + dist y ((i : ℝ) ^ 2) :=
        dist_triangle x y ((i : ℝ) ^ 2)
      linarith
    linarith

private theorem exists_trigger_example45Seq (N : ℕ) :
    ∃ i ≥ N,
      (example45Seq i + 1) * (example45Seq i) ^ (1 / 2 : ℝ) + (example45Seq i + 1) <
        ((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
  by_contra h
  push Not at h
  have hconst : ∀ i ≥ N, example45Seq i = example45Seq N := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      have hk_not : ¬((example45Seq k + 1) * (example45Seq k) ^ (1 / 2 : ℝ) +
          (example45Seq k + 1) < ((k + 1 : ℕ) : ℝ) ^ 2 - (k : ℝ) ^ 2) :=
        not_lt.mpr (h k hk)
      have hstep : example45Seq (k + 1) = example45Seq k := by
        dsimp [example45Seq]
        exact ite_eq_right_iff.mpr fun hlt ↦ (hk_not hlt).elim
      rw [hstep, ih]
  set M : ℝ := (example45Seq N + 1) * (example45Seq N) ^ (1 / 2 : ℝ) + (example45Seq N + 1)
  obtain ⟨m, hm⟩ := exists_nat_gt M
  let i : ℕ := max N m
  have hiN : N ≤ i := le_max_left N m
  have him : (m : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (le_max_right N m)
  have hi_not := h i hiN
  rw [hconst i hiN] at hi_not
  have hd : ((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 = 2 * (i : ℝ) + 1 := by
    push_cast
    ring
  have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
  linarith

private theorem exists_nat_le_example45Seq (n : ℕ) :
    ∃ N : ℕ, (n : ℝ) ≤ example45Seq N := by
  induction n with
  | zero => exact ⟨0, by simp [example45Seq]⟩
  | succ n ih =>
    rcases ih with ⟨N, hN⟩
    obtain ⟨i, hiN, htrig⟩ := exists_trigger_example45Seq N
    refine ⟨i + 1, ?_⟩
    have hNi : example45Seq N ≤ example45Seq i := example45Seq_mono hiN
    have hd : 1 ≤ ((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
      have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
      push_cast
      linarith
    have hstep : example45Seq (i + 1) =
        example45Seq i + (((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) := by
      dsimp [example45Seq]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot htrig).elim
    push_cast
    linarith

/-- **Example 4.5 (`\label{exlip}`, `sparse.tex:823–844`)**: there exists a $1$-Lipschitz map
$f : \mathbb{R} \to \mathbb{R}$ with $f(0) = 0$ such that the image $f(\{i^2 : i \in \mathbb{N}\})$
of the $(1/2)$-connected set `squaresSet` is not $(1/2)$-connected. -/
theorem example_4_5_lipschitz_not_isAlphaConnected :
    ∃ f : ℝ → ℝ, LipschitzWith 1 f ∧ f 0 = 0 ∧
      ¬IsAlphaConnected (0 : ℝ) (1 / 2) (f '' squaresSet) := by
  refine ⟨example45Map, lipschitzWith_example45Map, ?_, ?_⟩
  · simpa [example45Seq] using example45Map_sq 0
  · rw [isAlphaConnected_iff]
    rintro ⟨K, hK, hconn⟩
    have himg : example45Map '' squaresSet = range example45Seq := by
      ext y
      simp only [squaresSet_def, mem_image, mem_range, exists_exists_eq_and, example45Map_sq]
    have h0 : example45Seq 0 = 0 := rfl
    rw [himg, ← h0,
      remark_4_2_isAlphaKConnected_range_iff example45Seq_mono (by norm_num) hK.le] at hconn
    obtain ⟨n, hn⟩ := exists_nat_gt K
    obtain ⟨N, hN⟩ := exists_nat_le_example45Seq n
    obtain ⟨i, hiN, htrig⟩ := exists_trigger_example45Seq N
    have hclose := hconn i
    rw [isAlphaKClose_iff, h0] at hclose
    have hy0 : 0 ≤ example45Seq i := example45Seq_nonneg i
    have hle : example45Seq i ≤ example45Seq (i + 1) := example45Seq_mono (Nat.le_succ i)
    have hd1 : dist (example45Seq i) 0 = example45Seq i := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0]
    have hd2 : dist (example45Seq (i + 1)) 0 = example45Seq (i + 1) := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy0.trans hle)]
    have hstep : example45Seq (i + 1) =
        example45Seq i + (((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2) := by
      dsimp [example45Seq]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot htrig).elim
    have hd12 : dist (example45Seq i) (example45Seq (i + 1)) =
        ((i + 1 : ℕ) : ℝ) ^ 2 - (i : ℝ) ^ 2 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), hstep]
      ring
    rw [hd1, hd2, min_eq_left hle, hd12] at hclose
    have hKi : K ≤ example45Seq i + 1 := by
      have : example45Seq N ≤ example45Seq i := example45Seq_mono hiN
      linarith
    have hpow : 0 ≤ (example45Seq i) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0 _
    have hmul : K * (example45Seq i) ^ (1 / 2 : ℝ) ≤
        (example45Seq i + 1) * (example45Seq i) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hKi hpow
    linarith

/-! ### Remark 4.10: $0$-Connectedness as Coarse Connectedness (`sparse.tex:994–998`) -/

/-- At $\alpha = 0$, $(\alpha, K)$-closeness reduces to $d(x, y) \le 2 K$, independently of the
basepoint (`sparse.tex:994–996`). -/
theorem isAlphaKClose_zero_iff_dist_le {x₀ : X} {K : ℝ} {x y : X} :
    IsAlphaKClose x₀ 0 K x y ↔ dist x y ≤ 2 * K := by
  rw [isAlphaKClose_iff, Real.rpow_zero, mul_one]
  constructor <;> intro h <;> linarith

omit [PseudoMetricSpace X] in
private theorem reflTransGen_chain_iff {r : X → X → Prop} {S : Set X} {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) :
    Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ r a b) x y ↔
      ∃ (n : ℕ) (c : ℕ → X),
        c 0 = x ∧ c n = y ∧ (∀ i ≤ n, c i ∈ S) ∧ ∀ i < n, r (c i) (c (i + 1)) := by
  constructor
  · intro h
    induction h with
    | refl =>
      exact ⟨0, fun _ ↦ x, rfl, rfl, fun _ _ ↦ hx, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | @tail b c hxb hbc ih =>
      rcases ih hbc.1 with ⟨n, f, hf0, hfn, hfS, hfstep⟩
      refine ⟨n + 1, fun i ↦ if i ≤ n then f i else c, by simp [hf0], by simp, ?_, ?_⟩
      · intro i hi
        dsimp only
        split_ifs with hin
        · exact hfS i hin
        · exact hbc.2.1
      · intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp hi
        dsimp only
        simp only [hin, ↓reduceIte]
        by_cases hi1 : i + 1 ≤ n
        · simp only [hi1, ↓reduceIte]
          exact hfstep i hi1
        · have hin_eq : i = n := by omega
          rw [hin_eq]
          simp only [show ¬(n + 1 ≤ n) by omega, ↓reduceIte, hfn]
          exact hbc.2.2
  · rintro ⟨n, c, hc0, hcn, hcS, hstep⟩
    rw [← hc0, ← hcn]
    clear hc0 hcn
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      have ih' := ih (fun i hi ↦ hcS i (hi.trans (Nat.le_succ k)))
        (fun i hi ↦ hstep i (hi.trans (Nat.lt_succ_self k)))
      exact ih'.tail ⟨hcS k (Nat.le_succ k), hcS (k + 1) le_rfl,
        hstep k (Nat.lt_succ_self k)⟩

/-- At $\alpha = 0$, a subset $S \subseteq X$ is $(0, K)$-connected if and only if every pair of
points in $S$ is joined by a finite $2 K$-chain in $S$ (`sparse.tex:994–996`). -/
theorem isAlphaKConnected_zero_iff_chain (x₀ : X) (K : ℝ) (S : Set X) :
    IsAlphaKConnected x₀ 0 K S ↔
      ∀ x ∈ S, ∀ y ∈ S,
        ∃ (n : ℕ) (c : ℕ → X),
          c 0 = x ∧ c n = y ∧ (∀ i ≤ n, c i ∈ S) ∧ ∀ i < n, dist (c i) (c (i + 1)) ≤ 2 * K := by
  rw [isAlphaKConnected_iff]
  refine ⟨fun h x hx y hy ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · have hrel := (isAlphaKChained_iff.mp (h x hx y hy)).2.2
    have hrel' : Relation.ReflTransGen
        (fun a b ↦ a ∈ S ∧ b ∈ S ∧ dist a b ≤ 2 * K) x y := by
      clear hx hy
      induction hrel with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        exact ih.tail ⟨hbc.1, hbc.2.1, isAlphaKClose_zero_iff_dist_le.mp hbc.2.2⟩
    exact (reflTransGen_chain_iff (r := fun a b ↦ dist a b ≤ 2 * K) hx hy).mp hrel'
  · rw [isAlphaKChained_iff]
    refine ⟨hx, hy, ?_⟩
    have hrel' := (reflTransGen_chain_iff (r := fun a b ↦ dist a b ≤ 2 * K) hx hy).mpr
      (h x hx y hy)
    clear hx hy
    induction hrel' with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      exact ih.tail ⟨hbc.1, hbc.2.1, isAlphaKClose_zero_iff_dist_le.mpr hbc.2.2⟩

/-- **Remark 4.10 (`sparse.tex:994–996`)**, chain form: $0$-connectedness of $S \subseteq X$
coincides with Gromov's coarse / long-range connectedness ($R$-chain connectedness for some
$R > 0$), independently of the basepoint $x_0$. -/
theorem remark_4_10_isAlphaConnected_zero_iff_coarse_connected (x₀ : X) (S : Set X) :
    IsAlphaConnected x₀ 0 S ↔
      ∃ R > (0 : ℝ), ∀ x ∈ S, ∀ y ∈ S,
        ∃ (n : ℕ) (c : ℕ → X),
          c 0 = x ∧ c n = y ∧ (∀ i ≤ n, c i ∈ S) ∧ ∀ i < n, dist (c i) (c (i + 1)) ≤ R := by
  rw [isAlphaConnected_iff]
  constructor
  · rintro ⟨K, hK, hconn⟩
    exact ⟨2 * K, by positivity, (isAlphaKConnected_zero_iff_chain x₀ K S).mp hconn⟩
  · rintro ⟨R, hR, hchain⟩
    refine ⟨R / 2, by positivity, (isAlphaKConnected_zero_iff_chain x₀ (R / 2) S).mpr ?_⟩
    simpa [show 2 * (R / 2) = R by ring] using hchain

/-- **Remark 4.10 (`sparse.tex:994–996`)**, `ReflTransGen` form: $0$-connectedness of
$S \subseteq X$ is equivalent to $R$-chain connectedness for some $R > 0$ via transitive closure
of `{ (a, b) ∈ S × S | d(a, b) ≤ R }`. -/
theorem remark_4_10_isAlphaConnected_zero_iff_reflTransGen (x₀ : X) (S : Set X) :
    IsAlphaConnected x₀ 0 S ↔
      ∃ R > (0 : ℝ), ∀ x ∈ S, ∀ y ∈ S,
        Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ dist a b ≤ R) x y := by
  rw [remark_4_10_isAlphaConnected_zero_iff_coarse_connected]
  exact exists_congr fun R ↦ and_congr_right fun _ ↦
    ⟨fun h x hx y hy ↦ (reflTransGen_chain_iff hx hy).mpr (h x hx y hy),
     fun h x hx y hy ↦ (reflTransGen_chain_iff hx hy).mp (h x hx y hy)⟩

/-- At $\alpha = 0$, the real $(0, K)$-ray is the arithmetic progression $a_n = 2 K n$. -/
@[simp]
theorem realAlphaKRay_zero_alpha (K : ℝ) (n : ℕ) :
    realAlphaKRay 0 K n = 2 * K * (n : ℝ) := by
  induction n with
  | zero => simp [realAlphaKRay_zero]
  | succ k ih =>
    rw [realAlphaKRay_succ, ih, Real.rpow_zero, mul_one, Nat.cast_add, Nat.cast_one]
    ring

end AlphaConnectedBasic

end Papers.arxiv_2606_12202
