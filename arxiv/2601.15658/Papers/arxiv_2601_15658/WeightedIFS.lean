module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aiswarya T, Srijanani Anurag Prasad,
   "Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal
   Interpolation Function", arXiv:2601.15658, https://arxiv.org/abs/2601.15658. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15658.Preliminaries
public import Papers.arxiv_2601_15658.Setup

/-!
# Compact Vertical Invariance and Weighted Skew-Product Edelstein IFS

Formalization of the compact vertical invariance construction and weighted skew-product Edelstein
IFS from Section 3 (, lines 164–178) of Aiswarya T and Srijanani Anurag Prasad,
*Construction and Box-counting Dimension of the Edelstein Hidden Variable Fractal Interpolation
Function* (`arXiv:2601.15658v1`): compact vertical invariance
(`Papers.arxiv_2601_15658.IsEHVFIFInvariantCompact`), the weighted skew-product Edelstein IFS
and Euclidean metric equivalence (`Papers.arxiv_2601_15658.ehvfifWeightedIFSMap`,
`Papers.arxiv_2601_15658.ehvfifAttractor`), and homeomorphism conjugation of IFS attractors
(`Papers.arxiv_2601_15658.isIFSAttractor_map_homeomorph`).

## Main declarations

- `Papers.arxiv_2601_15658.IsEHVFIFInvariantCompact`,
  `Papers.arxiv_2601_15658.exists_ehvfifInvariantCompact_of_strictColumnBounded`,
  `Papers.arxiv_2601_15658.exists_ehvfifInvariantCompact_of_bddRange`: compact vertical invariance
  and existence.
- `Papers.arxiv_2601_15658.ehvfifProdIFSMap`,
  `Papers.arxiv_2601_15658.ehvfifWeightedIFSMap`,
  `Papers.arxiv_2601_15658.ehvfifEuclideanEmbed`,
  `Papers.arxiv_2601_15658.lipschitzWith_ehvfifEuclideanEmbed_toProd`,
  `Papers.arxiv_2601_15658.antilipschitzWith_ehvfifEuclideanEmbed_toProd`,
  `Papers.arxiv_2601_15658.isIFSAttractor_map_homeomorph`,
  `Papers.arxiv_2601_15658.exists_theta_isEdelsteinContractive_ehvfifWeightedIFSMap`,
  `Papers.arxiv_2601_15658.existsUnique_attractor_ehvfifProdIFSMap`,
  `Papers.arxiv_2601_15658.ehvfifAttractor`: weighted skew-product Edelstein IFS, Euclidean
  equivalence, and unique compact attractor.

## Source correspondence

- `main.tex` (, lines 164–178):
  - Line 164: `Papers.arxiv_2601_15658.IsEHVFIFInvariantCompact`,
    `Papers.arxiv_2601_15658.exists_ehvfifInvariantCompact_of_strictColumnBounded`,
    `Papers.arxiv_2601_15658.exists_ehvfifInvariantCompact_of_bddRange`.
  - Lines 164–167 (`\eqref{defw_i}`): `Papers.arxiv_2601_15658.ehvfifProdIFSMap`,
    `Papers.arxiv_2601_15658.ehvfifWeightedIFSMap`.
  - Theorem 2 (lines 176–178, IFS part):
    `Papers.arxiv_2601_15658.exists_theta_isEdelsteinContractive_ehvfifWeightedIFSMap`,
    `Papers.arxiv_2601_15658.ehvfifAttractor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_15658

open Dynamics

section InvariantCompact

open Set Metric

private lemma dist_L1_eq_abs (u v : WithLp 1 (ℝ × ℝ)) :
    dist u v = |u.fst - v.fst| + |u.snd - v.snd| := by
  rw [WithLp.prod_dist_eq_of_L1, Real.dist_eq, Real.dist_eq]

private lemma dist_L1_zero (u : WithLp 1 (ℝ × ℝ)) : dist u 0 = |u.fst| + |u.snd| := by
  rw [dist_L1_eq_abs]; simp

private lemma isCompact_closedBall_withLp_one (R : ℝ) :
    IsCompact (closedBall (0 : WithLp 1 (ℝ × ℝ)) R) := by
  have hbox : IsCompact (WithLp.toLp 1 '' (Icc (-R) R ×ˢ Icc (-R) R)) :=
    (isCompact_Icc.prod isCompact_Icc).image (WithLp.prod_continuous_toLp 1 ℝ ℝ)
  refine hbox.of_isClosed_subset isClosed_closedBall fun u hu ↦ ?_
  have hdist : |u.fst| + |u.snd| ≤ R := by rwa [← dist_L1_zero, ← mem_closedBall]
  exact ⟨(u.fst, u.snd),
    ⟨abs_le.mp (by linarith [abs_nonneg u.snd]), abs_le.mp (by linarith [abs_nonneg u.fst])⟩, rfl⟩

/-- Compact invariance predicate for $K \subseteq \mathrm{WithLp}\,1\,(\mathbb{R} \times
\mathbb{R})$: $K$ is compact, contains all nodes $(v_k, w_k)$, and satisfies $F_j(x, u) \in K$
for all $j \in \mathrm{Fin}\,N$, $x \in [t_0, t_N]$, and $u \in K$. -/
def IsEHVFIFInvariantCompact {N : ℕ} (t v w : Fin (N + 1) → ℝ)
    (b c d e s r p q : Fin N → ℝ → ℝ) (K : Set (WithLp 1 (ℝ × ℝ))) : Prop :=
  IsCompact K ∧ (∀ k : Fin (N + 1), WithLp.toLp 1 (v k, w k) ∈ K) ∧
    ∀ j : Fin N, ∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ u ∈ K,
      ehvfifVerticalMap b c d e s r p q j x u ∈ K

/-- Definitional unfolding of `IsEHVFIFInvariantCompact`. -/
lemma isEHVFIFInvariantCompact_def {N : ℕ} (t v w : Fin (N + 1) → ℝ)
    (b c d e s r p q : Fin N → ℝ → ℝ) (K : Set (WithLp 1 (ℝ × ℝ))) :
    IsEHVFIFInvariantCompact t v w b c d e s r p q K =
      (IsCompact K ∧ (∀ k : Fin (N + 1), WithLp.toLp 1 (v k, w k) ∈ K) ∧
        ∀ j : Fin N, ∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ u ∈ K,
          ehvfifVerticalMap b c d e s r p q j x u ∈ K) := rfl

section API

variable {N : ℕ} {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
  {K : Set (WithLp 1 (ℝ × ℝ))}

@[simp, grind =]
lemma isEHVFIFInvariantCompact_iff :
    IsEHVFIFInvariantCompact t v w b c d e s r p q K ↔
      IsCompact K ∧ (∀ k : Fin (N + 1), WithLp.toLp 1 (v k, w k) ∈ K) ∧
        ∀ j : Fin N, ∀ x ∈ Icc (t 0) (t (Fin.last N)), ∀ u ∈ K,
          ehvfifVerticalMap b c d e s r p q j x u ∈ K := Iff.rfl

/-- Compactness of `K` from `IsEHVFIFInvariantCompact`. -/
lemma IsEHVFIFInvariantCompact.isCompact
    (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K) : IsCompact K := hK.1

/-- Membership of the $k$-th vertical data node $(v_k, w_k)$ in `K`. -/
lemma IsEHVFIFInvariantCompact.node_mem
    (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K) (k : Fin (N + 1)) :
    WithLp.toLp 1 (v k, w k) ∈ K := hK.2.1 k

/-- Vertical invariance $F_j(x, u) \in K$ for $x \in [t_0, t_N]$ and $u \in K$. -/
lemma IsEHVFIFInvariantCompact.ehvfifVerticalMap_mem
    (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K) (j : Fin N) {x : ℝ}
    (hx : x ∈ Icc (t 0) (t (Fin.last N))) {u : WithLp 1 (ℝ × ℝ)} (hu : u ∈ K) :
    ehvfifVerticalMap b c d e s r p q j x u ∈ K := hK.2.2 j x hx u hu

/-- Every set satisfying `IsEHVFIFInvariantCompact` is nonempty. -/
lemma IsEHVFIFInvariantCompact.nonempty
    (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K) : K.Nonempty :=
  ⟨WithLp.toLp 1 (v 0, w 0), hK.node_mem 0⟩

end API

section Existence

variable {N : ℕ} [NeZero N] (t v w : Fin (N + 1) → ℝ) {b c d e s r p q : Fin N → ℝ → ℝ}

private lemma abs_linear_comb_le (b₀ c₀ s₀ r₀ p₀ : ℝ) :
    |b₀ * s₀ + c₀ * r₀ + p₀| ≤ |b₀| * |s₀| + |c₀| * |r₀| + |p₀| := by
  have h1 := abs_add_le (b₀ * s₀ + c₀ * r₀) p₀
  have h2 := abs_add_le (b₀ * s₀) (c₀ * r₀)
  rw [abs_mul, abs_mul] at h2
  linarith

/-- Under `IsStrictColumnBounded`, continuous $b_j, c_j, d_j, e_j, p_j, q_j$ on
$[t_0, t_N]$, and Edelstein-contractive $s_j, r_j$ ($N \ge 1$), there exists $R \ge 0$ such that
`Metric.closedBall 0 R` satisfies `IsEHVFIFInvariantCompact`. -/
theorem exists_closedBall_ehvfifInvariantCompact_of_strictColumnBounded
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j)) :
    ∃ R : ℝ, 0 ≤ R ∧ IsEHVFIFInvariantCompact t v w b c d e s r p q (closedBall 0 R) := by
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  let γfn : Fin N → ℝ := fun j ↦
    max (supNormOn I (b j) + supNormOn I (d j)) (supNormOn I (c j) + supNormOn I (e j))
  let γ : ℝ := Finset.univ.sup' Finset.univ_nonempty γfn
  have hγ_lt : γ < 1 := (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦
    max_lt (hcol j).1 (hcol j).2
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  let Cfn : Fin N → ℝ := fun j ↦ |s j 0| + |r j 0| + supNormOn I (p j) + supNormOn I (q j)
  let C₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty Cfn
  let R_nodes : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ |v k| + |w k|
  have hRn_nn : 0 ≤ R_nodes := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (Finset.le_sup' (fun k : Fin (N + 1) ↦ |v k| + |w k|) (Finset.mem_univ 0))
  let R : ℝ := max R_nodes (C₀ / (1 - γ))
  refine ⟨R, hRn_nn.trans (le_max_left _ _), isCompact_closedBall_withLp_one R, fun k ↦ ?_,
    fun j x hx u hu ↦ ?_⟩
  · rw [mem_closedBall, dist_L1_zero, WithLp.toLp_fst, WithLp.toLp_snd]
    exact (Finset.le_sup' (fun i : Fin (N + 1) ↦ |v i| + |w i|) (Finset.mem_univ k)).trans
      (le_max_left _ _)
  · rw [mem_closedBall] at hu ⊢
    have hbd_γ : |b j x| + |d j x| ≤ γ :=
      (add_le_add (abs_le_supNormOn isCompact_Icc (hb j) hx)
        (abs_le_supNormOn isCompact_Icc (hd j) hx)).trans
        ((le_max_left _ _).trans (Finset.le_sup' γfn (Finset.mem_univ j)))
    have hce_γ : |c j x| + |e j x| ≤ γ :=
      (add_le_add (abs_le_supNormOn isCompact_Icc (hc j) hx)
        (abs_le_supNormOn isCompact_Icc (he j) hx)).trans
        ((le_max_right _ _).trans (Finset.le_sup' γfn (Finset.mem_univ j)))
    have hs0 : |s j u.fst - s j 0| ≤ |u.fst| := by
      simpa only [Real.dist_eq, sub_zero] using (hs j).dist_le u.fst 0
    have hr0 : |r j u.snd - r j 0| ≤ |u.snd| := by
      simpa only [Real.dist_eq, sub_zero] using (hr j).dist_le u.snd 0
    have hγ_nn : 0 ≤ γ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hbd_γ
    have hdiff : dist (ehvfifVerticalMap b c d e s r p q j x u)
        (ehvfifVerticalMap b c d e s r p q j x 0) ≤ γ * dist u 0 := by
      have hcol_le := dist_ehvfifVerticalMap_le_column_sum b c d e s r p q j x u 0
      simp only [WithLp.zero_fst, WithLp.zero_snd] at hcol_le
      have hm1 := (mul_le_mul_of_nonneg_right hbd_γ (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hs0 hγ_nn)
      have hm2 := (mul_le_mul_of_nonneg_right hce_γ (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hr0 hγ_nn)
      rw [dist_L1_zero]
      linarith
    have hzero : dist (ehvfifVerticalMap b c d e s r p q j x 0) 0 ≤ C₀ := by
      rw [dist_L1_zero, ehvfifVerticalMap_fst, ehvfifVerticalMap_snd, WithLp.zero_fst,
        WithLp.zero_snd]
      have ha1 := abs_linear_comb_le (b j x) (c j x) (s j 0) (r j 0) (p j x)
      have ha2 := abs_linear_comb_le (d j x) (e j x) (s j 0) (r j 0) (q j x)
      have hbd1 := mul_le_mul_of_nonneg_right (hbd_γ.trans hγ_lt.le) (abs_nonneg (s j 0))
      have hce1 := mul_le_mul_of_nonneg_right (hce_γ.trans hγ_lt.le) (abs_nonneg (r j 0))
      have hp_le := abs_le_supNormOn isCompact_Icc (hp j) hx
      have hq_le := abs_le_supNormOn isCompact_Icc (hq j) hx
      have hCj : Cfn j ≤ C₀ := Finset.le_sup' Cfn (Finset.mem_univ j)
      dsimp only [Cfn] at hCj
      linarith
    have hCR : C₀ ≤ R * (1 - γ) := (div_le_iff₀ h1γ_pos).mp (le_max_right R_nodes (C₀ / (1 - γ)))
    have hCR' : C₀ + γ * R ≤ R := by rw [show R * (1 - γ) = R - γ * R by ring] at hCR; linarith
    have hγR : γ * dist u 0 ≤ γ * R := mul_le_mul_of_nonneg_left hu hγ_nn
    have htri := dist_triangle (ehvfifVerticalMap b c d e s r p q j x u)
      (ehvfifVerticalMap b c d e s r p q j x 0) 0
    linarith

/-- Under `IsStrictColumnBounded`, continuous $b_j, c_j, d_j, e_j, p_j, q_j$ on
$[t_0, t_N]$, and Edelstein-contractive $s_j, r_j$ ($N \ge 1$), there exists a compact vertical
invariant set $K$ satisfying `IsEHVFIFInvariantCompact`. -/
theorem exists_ehvfifInvariantCompact_of_strictColumnBounded
    (hcol : IsStrictColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j)) :
    ∃ K : Set (WithLp 1 (ℝ × ℝ)), IsEHVFIFInvariantCompact t v w b c d e s r p q K :=
  let ⟨R, _, hR⟩ := exists_closedBall_ehvfifInvariantCompact_of_strictColumnBounded t v w hcol
    hb hc hd he hp hq hs hr
  ⟨closedBall 0 R, hR⟩

/-- Under `IsWeakColumnBounded` ($\le 1$), uniformly bounded $s_j, r_j$, and continuous
$b_j, c_j, d_j, e_j, p_j, q_j$ on $[t_0, t_N]$ ($N \ge 1$), there exists $R \ge 0$ such that
`Metric.closedBall 0 R` satisfies `IsEHVFIFInvariantCompact`. -/
theorem exists_closedBall_ehvfifInvariantCompact_of_bddRange
    (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hbdd : ∃ B : ℝ, ∀ j : Fin N, ∀ z : ℝ, |s j z| ≤ B ∧ |r j z| ≤ B) :
    ∃ R : ℝ, 0 ≤ R ∧ IsEHVFIFInvariantCompact t v w b c d e s r p q (closedBall 0 R) := by
  obtain ⟨B_raw, hB_raw⟩ := hbdd
  let B : ℝ := max B_raw 0
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  let Mfn : Fin N → ℝ := fun j ↦ 2 * B + supNormOn I (p j) + supNormOn I (q j)
  let R_nodes : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ |v k| + |w k|
  have hRn_nn : 0 ≤ R_nodes := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans
    (Finset.le_sup' (fun k : Fin (N + 1) ↦ |v k| + |w k|) (Finset.mem_univ 0))
  let R : ℝ := max R_nodes (Finset.univ.sup' Finset.univ_nonempty Mfn)
  refine ⟨R, hRn_nn.trans (le_max_left _ _), isCompact_closedBall_withLp_one R, fun k ↦ ?_,
    fun j x hx u _ ↦ ?_⟩
  · rw [mem_closedBall, dist_L1_zero, WithLp.toLp_fst, WithLp.toLp_snd]
    exact (Finset.le_sup' (fun i : Fin (N + 1) ↦ |v i| + |w i|) (Finset.mem_univ k)).trans
      (le_max_left _ _)
  · rw [mem_closedBall, dist_L1_zero, ehvfifVerticalMap_fst, ehvfifVerticalMap_snd]
    have hpt := hcol.abs_add_le_one isCompact_Icc hb hc hd he j hx
    have hsB : |s j u.fst| ≤ B := (hB_raw j u.fst).1.trans (le_max_left _ _)
    have hrB : |r j u.snd| ≤ B := (hB_raw j u.snd).2.trans (le_max_left _ _)
    have ha1 := abs_linear_comb_le (b j x) (c j x) (s j u.fst) (r j u.snd) (p j x)
    have ha2 := abs_linear_comb_le (d j x) (e j x) (s j u.fst) (r j u.snd) (q j x)
    have hm1 : (|b j x| + |d j x|) * |s j u.fst| ≤ 1 * B :=
      mul_le_mul hpt.1 hsB (abs_nonneg _) zero_le_one
    have hm2 : (|c j x| + |e j x|) * |r j u.snd| ≤ 1 * B :=
      mul_le_mul hpt.2 hrB (abs_nonneg _) zero_le_one
    have hp_le := abs_le_supNormOn isCompact_Icc (hp j) hx
    have hq_le := abs_le_supNormOn isCompact_Icc (hq j) hx
    have hMj : Mfn j ≤ R :=
      (Finset.le_sup' Mfn (Finset.mem_univ j)).trans (le_max_right _ _)
    dsimp only [Mfn] at hMj
    linarith

/-- Under `IsWeakColumnBounded`, continuous $b_j, c_j, d_j, e_j, p_j, q_j$ on
$[t_0, t_N]$, and uniformly bounded $s_j, r_j$ ($N \ge 1$), there exists a compact vertical
invariant set $K$ satisfying `IsEHVFIFInvariantCompact`. -/
theorem exists_ehvfifInvariantCompact_of_bddRange
    (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)
    (hb : ∀ j, ContinuousOn (b j) (Icc (t 0) (t (Fin.last N))))
    (hc : ∀ j, ContinuousOn (c j) (Icc (t 0) (t (Fin.last N))))
    (hd : ∀ j, ContinuousOn (d j) (Icc (t 0) (t (Fin.last N))))
    (he : ∀ j, ContinuousOn (e j) (Icc (t 0) (t (Fin.last N))))
    (hp : ∀ j, ContinuousOn (p j) (Icc (t 0) (t (Fin.last N))))
    (hq : ∀ j, ContinuousOn (q j) (Icc (t 0) (t (Fin.last N))))
    (hbdd : ∃ B : ℝ, ∀ j : Fin N, ∀ z : ℝ, |s j z| ≤ B ∧ |r j z| ≤ B) :
    ∃ K : Set (WithLp 1 (ℝ × ℝ)), IsEHVFIFInvariantCompact t v w b c d e s r p q K :=
  let ⟨R, _, hR⟩ := exists_closedBall_ehvfifInvariantCompact_of_bddRange t v w hcol
    hb hc hd he hp hq hbdd
  ⟨closedBall 0 R, hR⟩

end Existence

end InvariantCompact

section WeightedIFSAndAttractor

open Set TopologicalSpace
open scoped NNReal

section Defs

variable {N : ℕ} {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
  {K : Set (WithLp 1 (ℝ × ℝ))}

/-- Restricted skew-product IFS branch $g_j : [t_0, t_N] \times K \to [t_0, t_N] \times K$ sending
$(x, u)$ to $(L_j(x), F_j(x, u))$. -/
noncomputable def ehvfifProdIFSMap
    (ht : StrictMono t) (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
    (j : Fin N) (z : Icc (t 0) (t (Fin.last N)) × K) : Icc (t 0) (t (Fin.last N)) × K :=
  (⟨fifSubMap t j z.1.1, fifSubMap_mapsTo_Icc ht j z.1.2⟩,
   ⟨ehvfifVerticalMap b c d e s r p q j z.1.1 z.2.1, hK.ehvfifVerticalMap_mem j z.1.2 z.2.2⟩)

/-- Definitional unfolding of `ehvfifProdIFSMap`. -/
lemma ehvfifProdIFSMap_def
    (ht : StrictMono t) (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K) (j : Fin N)
    (z : Icc (t 0) (t (Fin.last N)) × K) :
    ehvfifProdIFSMap ht hK j z =
      (⟨fifSubMap t j z.1.1, fifSubMap_mapsTo_Icc ht j z.1.2⟩,
       ⟨ehvfifVerticalMap b c d e s r p q j z.1.1 z.2.1,
         hK.ehvfifVerticalMap_mem j z.1.2 z.2.2⟩) := rfl

@[simp, grind =]
lemma ehvfifProdIFSMap_fst_coe
    (ht : StrictMono t) (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K) (j : Fin N)
    (z : Icc (t 0) (t (Fin.last N)) × K) :
    ((ehvfifProdIFSMap ht hK j z).1 : ℝ) = fifSubMap t j z.1.1 := rfl

@[simp, grind =]
lemma ehvfifProdIFSMap_snd_coe
    (ht : StrictMono t) (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K) (j : Fin N)
    (z : Icc (t 0) (t (Fin.last N)) × K) :
    ((ehvfifProdIFSMap ht hK j z).2 : WithLp 1 (ℝ × ℝ)) =
      ehvfifVerticalMap b c d e s r p q j z.1.1 z.2.1 := rfl

/-- Compatibility of `ehvfifProdIFSMap` with `ehvfifIFSMap`. -/
lemma coe_ehvfifProdIFSMap_eq_ehvfifIFSMap
    (ht : StrictMono t) (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K) (j : Fin N)
    (z : Icc (t 0) (t (Fin.last N)) × K) :
    (((ehvfifProdIFSMap ht hK j z).1 : ℝ),
      ((ehvfifProdIFSMap ht hK j z).2 : WithLp 1 (ℝ × ℝ))) =
      ehvfifIFSMap t b c d e s r p q j (z.1.1, z.2.1) := rfl

/-- Restricted skew-product IFS branch $g_j$ lifted to
`Dynamics.WeightedSkewProd (Set.Icc (t 0) (t (Fin.last N))) K θ`. -/
noncomputable def ehvfifWeightedIFSMap
    (ht : StrictMono t) (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
    (θ : ℝ) (j : Fin N) (z : WeightedSkewProd (Icc (t 0) (t (Fin.last N))) K θ) :
    WeightedSkewProd (Icc (t 0) (t (Fin.last N))) K θ :=
  WeightedSkewProd.ofProd (ehvfifProdIFSMap ht hK j z.toProd)

/-- Definitional unfolding of `ehvfifWeightedIFSMap`. -/
lemma ehvfifWeightedIFSMap_def
    (ht : StrictMono t) (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
    (θ : ℝ) (j : Fin N) :
    ehvfifWeightedIFSMap ht hK θ j =
      fun z ↦ WeightedSkewProd.ofProd (ehvfifProdIFSMap ht hK j z.toProd) := rfl

@[simp, grind =]
lemma toProd_ehvfifWeightedIFSMap
    (ht : StrictMono t) (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
    (θ : ℝ) (j : Fin N) (z : WeightedSkewProd (Icc (t 0) (t (Fin.last N))) K θ) :
    (ehvfifWeightedIFSMap ht hK θ j z).toProd = ehvfifProdIFSMap ht hK j z.toProd := rfl

end Defs

section EuclideanEmbed

variable {N : ℕ} {t : Fin (N + 1) → ℝ} {K : Set (WithLp 1 (ℝ × ℝ))}

/-- Canonical embedding of $[t_0, t_N] \times K$ into Euclidean space
`WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ))`. -/
def ehvfifEuclideanEmbed
    (z : Icc (t 0) (t (Fin.last N)) × K) : WithLp 2 (ℝ × WithLp 2 (ℝ × ℝ)) :=
  WithLp.toLp 2 (z.1.1, WithLp.toLp 2 (z.2.1.fst, z.2.1.snd))

/-- Definitional unfolding of `ehvfifEuclideanEmbed`. -/
lemma ehvfifEuclideanEmbed_def (z : Icc (t 0) (t (Fin.last N)) × K) :
    ehvfifEuclideanEmbed z = WithLp.toLp 2 (z.1.1, WithLp.toLp 2 (z.2.1.fst, z.2.1.snd)) := rfl

@[simp, grind =]
lemma fst_ehvfifEuclideanEmbed (z : Icc (t 0) (t (Fin.last N)) × K) :
    (ehvfifEuclideanEmbed z).fst = z.1.1 := rfl

@[simp, grind =]
lemma snd_ehvfifEuclideanEmbed (z : Icc (t 0) (t (Fin.last N)) × K) :
    (ehvfifEuclideanEmbed z).snd = WithLp.toLp 2 (z.2.1.fst, z.2.1.snd) := rfl

private lemma dist_ehvfifEuclideanEmbed_sq (z z' : Icc (t 0) (t (Fin.last N)) × K) :
    dist (ehvfifEuclideanEmbed z) (ehvfifEuclideanEmbed z') ^ 2 =
      (z.1.1 - z'.1.1) ^ 2 + (z.2.1.fst - z'.2.1.fst) ^ 2 + (z.2.1.snd - z'.2.1.snd) ^ 2 := by
  rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
  simp only [fst_ehvfifEuclideanEmbed, snd_ehvfifEuclideanEmbed, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs, sq_abs]
  ring

end EuclideanEmbed

private lemma sum_three_sq_le_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a ^ 2 + b ^ 2 + c ^ 2 ≤ (a + b + c) ^ 2 := by nlinarith

/-- Upper Lipschitz bound comparing the Euclidean metric on $[t_0, t_N] \times K$ with
`Dynamics.WeightedSkewProd` for any $\theta > 0$. -/
theorem lipschitzWith_ehvfifEuclideanEmbed_toProd {N : ℕ} {t : Fin (N + 1) → ℝ}
    {K : Set (WithLp 1 (ℝ × ℝ))} {θ : ℝ} [Fact (0 < θ)] :
    LipschitzWith ⟨max 1 θ⁻¹, zero_le_one.trans (le_max_left _ _)⟩
      (ehvfifEuclideanEmbed ∘
        WeightedSkewProd.toProd (X := Icc (t 0) (t (Fin.last N))) (Y := K) (θ := θ)) := by
  have hθ : 0 < θ := Fact.out
  refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
  let dx : ℝ := |u.toProd.1.1 - v.toProd.1.1|
  let dv : ℝ := |u.toProd.2.1.fst - v.toProd.2.1.fst|
  let dw : ℝ := |u.toProd.2.1.snd - v.toProd.2.1.snd|
  have hsq : dist (ehvfifEuclideanEmbed u.toProd) (ehvfifEuclideanEmbed v.toProd) ^ 2 ≤
      (dx + dv + dw) ^ 2 := by
    rw [dist_ehvfifEuclideanEmbed_sq, ← sq_abs (u.toProd.1.1 - v.toProd.1.1),
      ← sq_abs (u.toProd.2.1.fst - v.toProd.2.1.fst),
      ← sq_abs (u.toProd.2.1.snd - v.toProd.2.1.snd)]
    exact sum_three_sq_le_add_sq (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
  have hd_euc : dist (ehvfifEuclideanEmbed u.toProd) (ehvfifEuclideanEmbed v.toProd) ≤
      dx + dv + dw := (sq_le_sq₀ dist_nonneg (by positivity)).mp hsq
  have h1 : dx ≤ max 1 θ⁻¹ * dx :=
    (one_mul dx).symm.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have h2 : dv + dw ≤ max 1 θ⁻¹ * (θ * (dv + dw)) := by
    calc dv + dw = θ⁻¹ * (θ * (dv + dw)) := (inv_mul_cancel_left₀ hθ.ne' _).symm
      _ ≤ max 1 θ⁻¹ * (θ * (dv + dw)) := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (mul_nonneg hθ.le (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  change dist (ehvfifEuclideanEmbed u.toProd) (ehvfifEuclideanEmbed v.toProd) ≤
    max 1 θ⁻¹ * dist u v
  rw [WeightedSkewProd.dist_eq, weightedSkewDist_apply, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, dist_L1_eq_abs, mul_add]
  exact hd_euc.trans (by rw [add_assoc]; exact add_le_add h1 h2)

/-- Anti-Lipschitz bound comparing `Dynamics.WeightedSkewProd` with the Euclidean metric on
$[t_0, t_N] \times K$ for any $\theta > 0$. -/
theorem antilipschitzWith_ehvfifEuclideanEmbed_toProd {N : ℕ} {t : Fin (N + 1) → ℝ}
    {K : Set (WithLp 1 (ℝ × ℝ))} {θ : ℝ} [Fact (0 < θ)] :
    AntilipschitzWith ⟨1 + 2 * θ, by linarith [(Fact.out : 0 < θ)]⟩
      (ehvfifEuclideanEmbed ∘
        WeightedSkewProd.toProd (X := Icc (t 0) (t (Fin.last N))) (Y := K) (θ := θ)) := by
  have hθ : 0 < θ := Fact.out
  refine AntilipschitzWith.of_le_mul_dist fun u v ↦ ?_
  let de : ℝ := dist (ehvfifEuclideanEmbed u.toProd) (ehvfifEuclideanEmbed v.toProd)
  have hde : 0 ≤ de := dist_nonneg
  have hsq := dist_ehvfifEuclideanEmbed_sq u.toProd v.toProd
  have hx_le : |u.toProd.1.1 - v.toProd.1.1| ≤ de :=
    (sq_le_sq₀ (abs_nonneg _) hde).mp (by
      rw [sq_abs]
      linarith [sq_nonneg (u.toProd.2.1.fst - v.toProd.2.1.fst),
        sq_nonneg (u.toProd.2.1.snd - v.toProd.2.1.snd)])
  have hv_le : |u.toProd.2.1.fst - v.toProd.2.1.fst| ≤ de :=
    (sq_le_sq₀ (abs_nonneg _) hde).mp (by
      rw [sq_abs]
      linarith [sq_nonneg (u.toProd.1.1 - v.toProd.1.1),
        sq_nonneg (u.toProd.2.1.snd - v.toProd.2.1.snd)])
  have hw_le : |u.toProd.2.1.snd - v.toProd.2.1.snd| ≤ de :=
    (sq_le_sq₀ (abs_nonneg _) hde).mp (by
      rw [sq_abs]
      linarith [sq_nonneg (u.toProd.1.1 - v.toProd.1.1),
        sq_nonneg (u.toProd.2.1.fst - v.toProd.2.1.fst)])
  have hθ_sum : θ * (|u.toProd.2.1.fst - v.toProd.2.1.fst| +
      |u.toProd.2.1.snd - v.toProd.2.1.snd|) ≤ θ * (2 * de) :=
    mul_le_mul_of_nonneg_left (by linarith) hθ.le
  change dist u v ≤ (1 + 2 * θ) * de
  rw [WeightedSkewProd.dist_eq, weightedSkewDist_apply, Subtype.dist_eq, Subtype.dist_eq,
    Real.dist_eq, dist_L1_eq_abs]
  linarith

/-- Conjugating an IFS by a homeomorphism maps its attractor forward to the attractor of the
conjugated IFS. -/
theorem isIFSAttractor_map_homeomorph {ι X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {f : ι → X → X} {g : ι → Y → Y}
    (hconj : ∀ j x, e (f j x) = g j (e x)) {A : NonemptyCompacts X}
    (hA : IsIFSAttractor f A) : IsIFSAttractor g (A.map e e.continuous) := by
  have himg : ∀ (B : Set X) (j : ι), g j '' (e '' B) = e '' (f j '' B) := fun B j ↦ by
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f j x, ⟨x, hx, rfl⟩, hconj j x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, (hconj j x).symm⟩
  rw [isIFSAttractor_iff]
  refine ⟨by simp_rw [NonemptyCompacts.coe_map, himg, ← image_iUnion, ← hA.iUnion_image_eq],
    fun B hB ↦ ?_⟩
  let B' : NonemptyCompacts X := B.map e.symm e.symm.continuous
  have hB_eq : (B : Set Y) = e '' (B' : Set X) := by
    simp [B', NonemptyCompacts.coe_map, image_image]
  have hB'_inv : (B' : Set X) = ⋃ j : ι, f j '' (B' : Set X) := by
    apply e.injective.image_injective
    rw [← hB_eq, image_iUnion]
    simp_rw [← himg]
    simpa only [hB_eq] using hB
  have hB'A : B' = A := hA.eq_of_iUnion_image_eq hB'_inv
  ext y
  simp [← hB'A, hB_eq, NonemptyCompacts.coe_map]

section RestrictedAttractor

variable {N : ℕ} (hN : 2 ≤ N)
  {t v w : Fin (N + 1) → ℝ} {b c d e s r p q : Fin N → ℝ → ℝ}
  {K : Set (WithLp 1 (ℝ × ℝ))} (ht : StrictMono t)
  (hK : IsEHVFIFInvariantCompact t v w b c d e s r p q K)
  (hb : ∀ j, ∃ L, LipschitzOnWith L (b j) (Icc (t 0) (t (Fin.last N))))
  (hc : ∀ j, ∃ L, LipschitzOnWith L (c j) (Icc (t 0) (t (Fin.last N))))
  (hd : ∀ j, ∃ L, LipschitzOnWith L (d j) (Icc (t 0) (t (Fin.last N))))
  (he : ∀ j, ∃ L, LipschitzOnWith L (e j) (Icc (t 0) (t (Fin.last N))))
  (hp : ∀ j, ∃ L, LipschitzOnWith L (p j) (Icc (t 0) (t (Fin.last N))))
  (hq : ∀ j, ∃ L, LipschitzOnWith L (q j) (Icc (t 0) (t (Fin.last N))))
  (hs : ∀ j, IsEdelsteinContractive (s j)) (hr : ∀ j, IsEdelsteinContractive (r j))
  (hcol : IsWeakColumnBounded (Icc (t 0) (t (Fin.last N))) b c d e)

include hN hb hc hd he hp hq hs hr hcol in
/-- For $N \ge 2$, strictly increasing nodes $t$, compact invariant $K$, Lipschitz functions
$b_j, c_j, d_j, e_j, p_j, q_j$ on $[t_0, t_N]$, Edelstein contractions $s_j, r_j$, and
`IsWeakColumnBounded`, there exists $\theta > 0$ such that `Dynamics.WeightedSkewProd` is
bi-Lipschitz equivalent to the Euclidean metric and every $g_j$ is Edelstein contractive. -/
theorem exists_theta_isEdelsteinContractive_ehvfifWeightedIFSMap :
    ∃ (θ : ℝ) (_ : Fact (0 < θ)),
      (∃ K₁ K₂ : ℝ≥0,
        LipschitzWith K₁
          (ehvfifEuclideanEmbed ∘
            WeightedSkewProd.toProd (X := Icc (t 0) (t (Fin.last N))) (Y := K) (θ := θ)) ∧
        AntilipschitzWith K₂
          (ehvfifEuclideanEmbed ∘
            WeightedSkewProd.toProd (X := Icc (t 0) (t (Fin.last N))) (Y := K) (θ := θ))) ∧
      ∀ j : Fin N, IsEdelsteinContractive (ehvfifWeightedIFSMap ht hK θ j) := by
  have : NeZero N := ⟨by omega⟩
  let I : Set ℝ := Icc (t 0) (t (Fin.last N))
  have hM_ex : ∀ j : Fin N, ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ I, ∀ x' ∈ I, ∀ vw ∈ K,
      dist (ehvfifVerticalMap b c d e s r p q j x vw)
        (ehvfifVerticalMap b c d e s r p q j x' vw) ≤ M * dist x x' := fun j ↦
    dist_ehvfifVerticalMap_t_le hK.isCompact (hs j).continuous (hr j).continuous
      (hb j).choose_spec (hc j).choose_spec (hd j).choose_spec (he j).choose_spec
      (hp j).choose_spec (hq j).choose_spec
  choose M hM_nn hM_le using hM_ex
  let M_max : ℝ := Finset.univ.sup' Finset.univ_nonempty M
  have hM_max_nn : 0 ≤ M_max :=
    (hM_nn ⟨0, NeZero.pos N⟩).trans (Finset.le_sup' M (Finset.mem_univ _))
  let a_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fifScaleCoeff t)
  have ha_lt_one : a_max < 1 :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ fifScaleCoeff_lt_one_of_two_le hN ht j
  let θ : ℝ := (1 - a_max) / (2 * (M_max + 1))
  have hθ_pos : 0 < θ := div_pos (sub_pos.mpr ha_lt_one) (by linarith)
  have _ : Fact (0 < θ) := ⟨hθ_pos⟩
  have haθ_lt : a_max + θ * M_max < 1 := by
    have hθ_prod : θ * (M_max + 1) = (1 - a_max) / 2 := by
      dsimp only [θ]
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by linarith : M_max + 1 ≠ 0)]
    have hθM : θ * M_max ≤ θ * (M_max + 1) := mul_le_mul_of_nonneg_left (by linarith) hθ_pos.le
    linarith
  refine ⟨θ, ⟨hθ_pos⟩, ⟨_, _, lipschitzWith_ehvfifEuclideanEmbed_toProd,
      antilipschitzWith_ehvfifEuclideanEmbed_toProd⟩, fun j z z' hzz' ↦ ?_⟩
  let x := z.toProd.1; let u := z.toProd.2; let x' := z'.toProd.1; let u' := z'.toProd.2
  have hF_ed : IsEdelsteinContractive (ehvfifVerticalMap b c d e s r p q j x'.1) :=
    hcol.isEdelsteinContractive_ehvfifVerticalMap isCompact_Icc
      (fun i ↦ (hb i).choose_spec.continuousOn) (fun i ↦ (hc i).choose_spec.continuousOn)
      (fun i ↦ (hd i).choose_spec.continuousOn) (fun i ↦ (he i).choose_spec.continuousOn)
      hs hr j x'.2
  rw [WeightedSkewProd.dist_eq, WeightedSkewProd.dist_eq, toProd_ehvfifWeightedIFSMap,
    toProd_ehvfifWeightedIFSMap, weightedSkewDist_apply, weightedSkewDist_apply,
    Subtype.dist_eq, Subtype.dist_eq, ehvfifProdIFSMap_fst_coe, ehvfifProdIFSMap_fst_coe,
    ehvfifProdIFSMap_snd_coe, ehvfifProdIFSMap_snd_coe, dist_fifSubMap_eq ht j]
  rcases ne_or_eq x x' with hxx' | hxx'
  · have hdx_pos : 0 < dist x.1 x'.1 := dist_pos.mpr fun h ↦ hxx' (Subtype.ext h)
    have htri : dist (ehvfifVerticalMap b c d e s r p q j x.1 u.1)
        (ehvfifVerticalMap b c d e s r p q j x'.1 u'.1) ≤
        M_max * dist x.1 x'.1 + dist u.1 u'.1 := by
      have ht1 := dist_triangle (ehvfifVerticalMap b c d e s r p q j x.1 u.1)
        (ehvfifVerticalMap b c d e s r p q j x'.1 u.1)
        (ehvfifVerticalMap b c d e s r p q j x'.1 u'.1)
      have hm1 := hM_le j x.1 x.2 x'.1 x'.2 u.1 u.2
      have hm2 := mul_le_mul_of_nonneg_right (Finset.le_sup' M (Finset.mem_univ j)) hdx_pos.le
      have hed := hF_ed.dist_le u.1 u'.1
      linarith
    have haj_le := mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fifScaleCoeff t) (Finset.mem_univ j)) hdx_pos.le
    have hθ_tri := mul_le_mul_of_nonneg_left htri hθ_pos.le
    have hmul_lt := mul_lt_mul_of_pos_right haθ_lt hdx_pos
    rw [Subtype.dist_eq x x', Subtype.dist_eq u u']
    linarith
  · have huu' : u.1 ≠ u'.1 := fun hu_eq ↦
      hzz' (WeightedSkewProd.toProd_inj.mp (Prod.ext hxx' (Subtype.ext hu_eq)))
    have hxx_val : x.1 = x'.1 := congrArg Subtype.val hxx'
    rw [hxx_val, Subtype.dist_eq x x', hxx_val, dist_self, mul_zero, zero_add, zero_add,
      Subtype.dist_eq u u']
    exact mul_lt_mul_of_pos_left (hF_ed.dist_lt huu') hθ_pos

include hN hb hc hd he hp hq hs hr hcol in
/-- Existence and uniqueness of the compact attractor of `ehvfifProdIFSMap`. -/
theorem existsUnique_attractor_ehvfifProdIFSMap :
    ∃! A : NonemptyCompacts (Icc (t 0) (t (Fin.last N)) × K),
      IsIFSAttractor (ehvfifProdIFSMap ht hK) A := by
  have : NeZero N := ⟨by omega⟩
  have _ : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  have _ : Nonempty (Icc (t 0) (t (Fin.last N))) :=
    ⟨⟨t 0, left_mem_Icc.mpr (ht.monotone (Fin.zero_le _))⟩⟩
  have _ : Nonempty K := hK.nonempty.to_subtype
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
  obtain ⟨θ, _, _, hf⟩ := exists_theta_isEdelsteinContractive_ehvfifWeightedIFSMap hN ht hK
    hb hc hd he hp hq hs hr hcol
  let e := WeightedSkewProd.homeomorphProd (Icc (t 0) (t (Fin.last N))) K θ
  have _ : CompactSpace (WeightedSkewProd (Icc (t 0) (t (Fin.last N))) K θ) := e.symm.compactSpace
  have hA := isIFSAttractor_map_homeomorph e (g := ehvfifProdIFSMap ht hK) (fun _ _ ↦ rfl)
    (isIFSAttractor_edelsteinIFSAttractor hf)
  exact ⟨_, hA, fun _ hB ↦ hA.unique hB⟩

/-- Unique attractor of the restricted EHVFIF iterated function system on $[t_0, t_N] \times K$. -/
noncomputable def ehvfifAttractor : NonemptyCompacts (Icc (t 0) (t (Fin.last N)) × K) :=
  (existsUnique_attractor_ehvfifProdIFSMap hN ht hK hb hc hd he hp hq hs hr hcol).choose

/-- Definitional unfolding of `ehvfifAttractor`. -/
lemma ehvfifAttractor_def :
    ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol =
      (existsUnique_attractor_ehvfifProdIFSMap hN ht hK hb hc hd he hp hq hs hr hcol).choose := rfl

/-- `ehvfifAttractor` satisfies `IsIFSAttractor`. -/
theorem isIFSAttractor_ehvfifAttractor :
    IsIFSAttractor (ehvfifProdIFSMap ht hK)
      (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol) :=
  (existsUnique_attractor_ehvfifProdIFSMap hN ht hK hb hc hd he hp hq hs hr hcol).choose_spec.1

/-- Set-level self-similarity equation $\bigcup_j g_j(A) = A$ for `ehvfifAttractor`. -/
@[simp]
theorem iUnion_image_ehvfifAttractor :
    (⋃ j : Fin N, ehvfifProdIFSMap ht hK j ''
        (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
          Set (Icc (t 0) (t (Fin.last N)) × K))) =
      (ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :
        Set (Icc (t 0) (t (Fin.last N)) × K)) :=
  (isIFSAttractor_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol).iUnion_image_eq.symm

/-- Uniqueness of nonempty compact solutions $B \subseteq [t_0, t_N] \times K$ to
$\bigcup_j g_j(B) = B$. -/
theorem eq_ehvfifAttractor_of_iUnion_image_eq
    {B : NonemptyCompacts (Icc (t 0) (t (Fin.last N)) × K)}
    (hB : (⋃ j : Fin N, ehvfifProdIFSMap ht hK j ''
      (B : Set (Icc (t 0) (t (Fin.last N)) × K))) =
      (B : Set (Icc (t 0) (t (Fin.last N)) × K))) :
    B = ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol :=
  (isIFSAttractor_ehvfifAttractor hN ht hK hb hc hd he hp hq hs hr hcol).eq_of_iUnion_image_eq
    hB.symm

end RestrictedAttractor

end WeightedIFSAndAttractor

end Papers.arxiv_2601_15658

end
