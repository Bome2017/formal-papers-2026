module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bourama Toni, "Beyond Archimedean
   Intelligence: Toward an Intrinsic p-Adic Theory of Learning", arXiv:2607.14562,
   https://arxiv.org/abs/2607.14562. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_14562.BallGeometry
public import Papers.arxiv_2607_14562.TruncatedSpace

/-!
# The Prefix--Ball Correspondence and Finite Truncation Preservation on $\mathbb{Z}_p$

This module formalizes Section 4.2 (`\label{prop:prefix}`, "Intrinsic hierarchy and finite
preservation") of Bourama Toni, *Beyond Archimedean Intelligence: Toward an Intrinsic $p$-Adic
Theory of Learning* (`arXiv:2607.14562`, `main.tex`).

Specifically, it establishes:

1. **Three-way Prefix--Ball Correspondence**: congruence modulo $p^k$,
   divisibility $p^k \mid x - y$, agreement of the first $k$ canonical base-$p$ digits, ultrametric
   proximity $|x - y|_p \le p^{-k}$, and membership $y \in B_{p^{-k}}[x]$ are all equivalent
   (`PadicLearning.prefix_ball_tfae`), including the explicit canonical base-$p$ power-series form
   (`PadicLearning.prefix_ball_tfae_of_digits`).
2. **Equality of Common-Prefix Depth, Valuation Depth, and Smallest Common Ball Depth**: defines
   the extended-natural common-prefix depth `PadicLearning.commonPrefixDepth` as the infimum of
   differing digit indices, proving `PadicLearning.commonPrefixDepth_eq_enatVal` for all
   $x, y \in \mathbb{Z}_p$ and equating its finite value for $x \neq y$ to
   `padicBallDepth p (smallestCommonPadicBall x y)`
   (`PadicLearning.commonPrefixDepth_toNat_eq_padicBallDepth`,
   `PadicLearning.smallestCommonPadicBall_eq_of_commonPrefixDepth`).
3. **Finite Truncation Preservation and Order Isomorphism through Depth $N$**: bridges
   `PadicLearning.padicBall` directly to `PadicLearning.truncProj` and `PadicLearning.truncBall`
   (including the coset description $\pi_N(a) + p^k(\mathbb{Z}/p^N\mathbb{Z})$), proves that
   $\pi_N$ preserves all ball inclusions, strict refinements, equalities, and separations through
   depth $N$, and packages this as the explicit inclusion-order isomorphism
   `PadicLearning.truncBallOrderIso` between admissible balls of depth $\le N$ in $\mathbb{Z}_p$
   and the finite ball hierarchy `PadicLearning.truncBallFamily p N` on
   $\mathbb{X}_N = \mathbb{Z}/p^N\mathbb{Z}$.

## Main declarations

- **Three-way Prefix--Ball Correspondence**:
  `PadicLearning.toZModPow_eq_iff_forall_digit_eq`,
  `PadicLearning.forall_digit_eq_iff_norm_sub_le`,
  `PadicLearning.mem_padicBall_iff_forall_digit_eq`,
  `PadicLearning.le_enatVal_sub_iff_forall_digit_eq`,
  `PadicLearning.prefix_ball_tfae`,
  `PadicLearning.prefix_ball_tfae_of_digits`.
- **Common-prefix depth, valuation depth, and smallest common ball**:
  `PadicLearning.commonPrefixDepth`, `PadicLearning.commonPrefixDepth_def`,
  `PadicLearning.commonPrefixDepth_self`, `PadicLearning.commonPrefixDepth_comm`,
  `PadicLearning.le_commonPrefixDepth_iff`, `PadicLearning.commonPrefixDepth_lt_iff`,
  `PadicLearning.mem_padicBall_iff_le_commonPrefixDepth`,
  `PadicLearning.commonPrefixDepth_eq_enatVal`,
  `PadicLearning.commonPrefixDepth_eq_top_iff`,
  `PadicLearning.commonPrefixDepth_eq_natCast_iff`,
  `PadicLearning.commonPrefixDepth_toNat_eq_padicBallDepth`,
  `PadicLearning.smallestCommonPadicBall_eq_of_commonPrefixDepth`.
- **Finite truncation preservation and hierarchy order isomorphism**:
  `PadicLearning.truncProj_image_padicBall`,
  `PadicLearning.truncProj_image_padicBall_eq_coset`,
  `PadicLearning.truncProj_preimage_truncBall_eq_padicBall`,
  `PadicLearning.truncProj_preimage_image_padicBall`,
  `PadicLearning.truncProj_preserves_padicBall_subset`,
  `PadicLearning.truncProj_preserves_padicBall_ssubset`,
  `PadicLearning.truncProj_preserves_padicBall_disjoint`,
  `PadicLearning.truncProj_preserves_padicBall_eq`,
  `PadicLearning.truncProj_eq_iff_le_commonPrefixDepth`,
  `PadicLearning.truncProj_mem_truncBall_iff_le_commonPrefixDepth`,
  `PadicLearning.truncProj_preimage_image_of_isPadicBall`,
  `PadicLearning.truncProj_image_mem_truncBallFamily`,
  `PadicLearning.isPadicBall_preimage_of_mem_truncBallFamily`,
  `PadicLearning.padicBallDepth_preimage_le_of_mem_truncBallFamily`,
  `PadicLearning.truncProj_preserves_subset_of_isPadicBall`,
  `PadicLearning.truncProj_preserves_ssubset_of_isPadicBall`,
  `PadicLearning.truncProj_preserves_disjoint_of_isPadicBall`,
  `PadicLearning.truncProj_preserves_eq_of_isPadicBall`,
  `PadicLearning.truncBallOrderIso`,
  `PadicLearning.truncBallOrderIso_apply`,
  `PadicLearning.truncBallOrderIso_symm_apply`,
  `PadicLearning.truncBallOrderIso_disjoint_iff`,
  `PadicLearning.finite_isPadicBall_depth_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.14562`):
- **Section 4.2** (`\label{prop:prefix}`, `lines 274–335`):
  - Congruence, digit-prefix agreement, and ultrametric proximity (`lines 278–291`, `299–313`):
    `PadicLearning.prefix_ball_tfae`, `PadicLearning.prefix_ball_tfae_of_digits`,
    `PadicLearning.toZModPow_eq_iff_forall_digit_eq`,
    `PadicLearning.forall_digit_eq_iff_norm_sub_le`,
    `PadicLearning.mem_padicBall_iff_forall_digit_eq`.
  - Equality of common-prefix depth, valuation depth, and smallest common ball depth
    (`lines 292–293`, `312`): `PadicLearning.commonPrefixDepth`,
    `PadicLearning.commonPrefixDepth_eq_enatVal`,
    `PadicLearning.commonPrefixDepth_toNat_eq_padicBallDepth`,
    `PadicLearning.smallestCommonPadicBall_eq_of_commonPrefixDepth`.
  - Coset image formula and preservation of inclusions and separations under $\pi_N$ through
    depth $N$ (`lines 293–296`, `316–329`): `PadicLearning.truncProj_image_padicBall`,
    `PadicLearning.truncProj_image_padicBall_eq_coset`,
    `PadicLearning.truncProj_preimage_image_padicBall`,
    `PadicLearning.truncProj_preserves_padicBall_subset`,
    `PadicLearning.truncProj_preserves_padicBall_ssubset`,
    `PadicLearning.truncProj_preserves_padicBall_disjoint`,
    `PadicLearning.truncProj_preserves_padicBall_eq`,
    `PadicLearning.truncBallOrderIso`.

## Formalization Notes

None.
-/

@[expose] public section

namespace PadicLearning

section PrefixBallEquivalence

/-- Congruence modulo $p^k$ in $\mathbb{Z}_p$ holds if and only if the first $k$ canonical
base-$p$ digits coincide. -/
theorem toZModPow_eq_iff_forall_digit_eq {p : ℕ} [Fact p.Prime] (k : ℕ) (x y : ℤ_[p]) :
    PadicInt.toZModPow k x = PadicInt.toZModPow k y ↔ ∀ j < k, x.digit j = y.digit j := by
  rw [← val_truncProj (p := p) k x, ← val_truncProj (p := p) k y, ← TruncSpace.ext_iff,
    truncProj_eq_iff_forall_digit_eq]

/-- Agreement of the first $k$ canonical base-$p$ digits of $x, y \in \mathbb{Z}_p$ is equivalent
to the ultrametric proximity bound $\|x - y\|_p \le p^{-k}$. -/
theorem forall_digit_eq_iff_norm_sub_le {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) (k : ℕ) :
    (∀ j < k, x.digit j = y.digit j) ↔ ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [← toZModPow_eq_iff_forall_digit_eq, ← mem_padicBall_iff_toZModPow, mem_padicBall_iff,
    norm_sub_rev]

/-- Membership $x \in B_{p^{-k}}[a]$ in `PadicLearning.padicBall` holds if and only if the first
$k$ canonical base-$p$ digits of $x$ and $a$ coincide. -/
theorem mem_padicBall_iff_forall_digit_eq {p : ℕ} [Fact p.Prime] {k : ℕ} {a x : ℤ_[p]} :
    x ∈ padicBall p k a ↔ ∀ j < k, x.digit j = a.digit j := by
  rw [mem_padicBall_iff_toZModPow, toZModPow_eq_iff_forall_digit_eq]
  simp_rw [eq_comm]

/-- The extended-natural valuation of $x - y$ is at least $k$ if and only if the first $k$
canonical base-$p$ digits of $x$ and $y$ coincide. -/
theorem le_enatVal_sub_iff_forall_digit_eq {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) (k : ℕ) :
    (k : ℕ∞) ≤ PadicInt.enatVal (x - y) ↔ ∀ j < k, x.digit j = y.digit j := by
  rw [PadicInt.le_enatVal_iff_norm_le, forall_digit_eq_iff_norm_sub_le]

/-- **The Prefix--Ball Correspondence**: for all $x, y \in \mathbb{Z}_p$ and $k \in \mathbb{N}$,
congruence modulo $p^k$, divisibility $p^k \mid x - y$, equality of the first $k$ canonical
base-$p$ digits, ultrametric proximity $\|x - y\|_p \le p^{-k}$, and membership in
`padicBall p k x` are all equivalent. -/
theorem prefix_ball_tfae {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) (k : ℕ) :
    List.TFAE
      [PadicInt.toZModPow k x = PadicInt.toZModPow k y,
       (p : ℤ_[p]) ^ k ∣ x - y,
       ∀ j < k, x.digit j = y.digit j,
       ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ)),
       y ∈ padicBall p k x] := by
  refine List.tfae_of_forall (b := y ∈ padicBall p k x) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl
  · exact mem_padicBall_iff_toZModPow.symm
  · rw [mem_padicBall_iff_dvd, dvd_sub_comm]
  · rw [mem_padicBall_iff_forall_digit_eq]
    simp_rw [eq_comm]
  · rw [mem_padicBall_iff, norm_sub_rev]
  · rfl

/-- **Prefix--Ball Correspondence in base-$p$ power-series form**: given canonical base-$p$
expansions $x = \sum_{j=0}^{\infty} a_j p^j$ and $y = \sum_{j=0}^{\infty} b_j p^j$ with
$a_j, b_j < p$, congruence modulo $p^k$, prefix agreement $a_j = b_j$ for all $j < k$, and the
ultrametric bound $\|x - y\|_p \le p^{-k}$ are equivalent for every $k \in \mathbb{N}$ (in
particular for $1 \le k$). -/
theorem prefix_ball_tfae_of_digits {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} {a b : ℕ → ℕ}
    (ha : ∀ j, a j < p) (hb : ∀ j, b j < p)
    (hx : x = ∑' j, (a j : ℤ_[p]) * (p : ℤ_[p]) ^ j)
    (hy : y = ∑' j, (b j : ℤ_[p]) * (p : ℤ_[p]) ^ j) (k : ℕ) :
    List.TFAE
      [PadicInt.toZModPow k x = PadicInt.toZModPow k y,
       ∀ j < k, a j = b j,
       ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ))] := by
  have hdig : (∀ j < k, a j = b j) ↔ ∀ j < k, x.digit j = y.digit j := by
    refine forall₂_congr fun j _ ↦ ?_
    rw [hx, hy, PadicInt.digit_tsum_natCast_mul_pow ha j,
      PadicInt.digit_tsum_natCast_mul_pow hb j]
  refine List.tfae_of_forall (b := ∀ j < k, x.digit j = y.digit j) fun P hP ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact toZModPow_eq_iff_forall_digit_eq k x y
  · exact hdig
  · exact (forall_digit_eq_iff_norm_sub_le x y k).symm

end PrefixBallEquivalence

section CommonPrefixDepth

/-- The common-prefix depth of $x, y \in \mathbb{Z}_p$ in $\mathbb{N}_\infty$, defined as the
infimum of indices $j \in \mathbb{N}$ at which the canonical base-$p$ digits $d_j(x)$ and
$d_j(y)$ differ (equal to $\top$ when $x = y$). -/
noncomputable def commonPrefixDepth {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) : ℕ∞ :=
  ⨅ (j : {j : ℕ // x.digit j ≠ y.digit j}), (j.1 : ℕ∞)

/-- Equational unfolding of `PadicLearning.commonPrefixDepth`. -/
theorem commonPrefixDepth_def {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    commonPrefixDepth x y = ⨅ (j : {j : ℕ // x.digit j ≠ y.digit j}), (j.1 : ℕ∞) := by
  rw [commonPrefixDepth]

/-- The common-prefix depth of any $p$-adic integer with itself is $\top$. -/
@[simp, grind =]
theorem commonPrefixDepth_self {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    commonPrefixDepth x x = ⊤ := by
  rw [commonPrefixDepth_def]
  exact top_unique (le_iInf fun j ↦ False.elim (j.2 rfl))

/-- Symmetry of `PadicLearning.commonPrefixDepth`. -/
theorem commonPrefixDepth_comm {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    commonPrefixDepth x y = commonPrefixDepth y x := by
  rw [commonPrefixDepth_def, commonPrefixDepth_def]
  refine le_antisymm
    (le_iInf fun j ↦ iInf_le_of_le ⟨j.1, j.2.symm⟩ le_rfl)
    (le_iInf fun j ↦ iInf_le_of_le ⟨j.1, j.2.symm⟩ le_rfl)

/-- Lower bound characterization of `PadicLearning.commonPrefixDepth`: $k$ is at most the
common-prefix depth of $x$ and $y$ if and only if their first $k$ canonical base-$p$ digits
coincide. -/
theorem le_commonPrefixDepth_iff {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} {k : ℕ} :
    (k : ℕ∞) ≤ commonPrefixDepth x y ↔ ∀ j < k, x.digit j = y.digit j := by
  rw [commonPrefixDepth_def]
  refine ⟨fun h j hj ↦ ?_, fun h ↦ le_iInf fun j ↦ ?_⟩
  · by_contra hne
    have hle : (k : ℕ∞) ≤ (j : ℕ∞) :=
      h.trans (iInf_le (fun m : {m : ℕ // x.digit m ≠ y.digit m} ↦ (m.1 : ℕ∞)) ⟨j, hne⟩)
    exact (Nat.cast_le.mp hle).not_gt hj
  · exact Nat.cast_le.mpr (Nat.le_of_not_lt fun hlt ↦ j.2 (h j.1 hlt))

/-- Strict upper bound characterization of `PadicLearning.commonPrefixDepth`. -/
theorem commonPrefixDepth_lt_iff {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} {k : ℕ} :
    commonPrefixDepth x y < (k : ℕ∞) ↔ ∃ j < k, x.digit j ≠ y.digit j := by
  rw [← not_le, le_commonPrefixDepth_iff]
  push Not
  rfl

/-- Membership in `PadicLearning.padicBall` is characterized by a lower bound on
`PadicLearning.commonPrefixDepth`. -/
theorem mem_padicBall_iff_le_commonPrefixDepth {p : ℕ} [Fact p.Prime] {k : ℕ} {a x : ℤ_[p]} :
    x ∈ padicBall p k a ↔ (k : ℕ∞) ≤ commonPrefixDepth x a := by
  rw [mem_padicBall_iff_forall_digit_eq, le_commonPrefixDepth_iff]

/-- **Coincidence of common-prefix depth and valuation depth**: for all $x, y \in \mathbb{Z}_p$,
the common-prefix depth equals `PadicInt.enatVal (x - y)`. -/
theorem commonPrefixDepth_eq_enatVal {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    commonPrefixDepth x y = PadicInt.enatVal (x - y) := by
  refine ENat.eq_of_forall_natCast_le_iff fun k ↦ ?_
  rw [le_commonPrefixDepth_iff, le_enatVal_sub_iff_forall_digit_eq]

/-- Two $p$-adic integers have common-prefix depth $\top$ if and only if they are equal. -/
@[simp]
theorem commonPrefixDepth_eq_top_iff {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) :
    commonPrefixDepth x y = ⊤ ↔ x = y := by
  rw [commonPrefixDepth_eq_enatVal, PadicInt.enatVal_eq_top_iff, sub_eq_zero]

/-- Characterization of exact finite common-prefix depth $k$ as agreeing on indices $< k$ and
differing at index $k$. -/
theorem commonPrefixDepth_eq_natCast_iff {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} {k : ℕ} :
    commonPrefixDepth x y = (k : ℕ∞) ↔
      (∀ j < k, x.digit j = y.digit j) ∧ x.digit k ≠ y.digit k := by
  refine ⟨fun h ↦ ⟨le_commonPrefixDepth_iff.mp h.symm.le, ?_⟩, fun ⟨hpre, hne⟩ ↦ ?_⟩
  · have hlt : commonPrefixDepth x y < ((k + 1 : ℕ) : ℕ∞) := by
      rw [h]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
    obtain ⟨j, hj_lt, hj_ne⟩ := commonPrefixDepth_lt_iff.mp hlt
    have hjk : j = k := by
      by_contra hne_k
      exact hj_ne (le_commonPrefixDepth_iff.mp h.symm.le j (by omega))
    exact hjk ▸ hj_ne
  · refine le_antisymm ?_ (le_commonPrefixDepth_iff.mpr hpre)
    rw [commonPrefixDepth_def]
    exact iInf_le (fun m : {m : ℕ // x.digit m ≠ y.digit m} ↦ (m.1 : ℕ∞)) ⟨k, hne⟩

/-- For distinct $x \ne y$ in $\mathbb{Z}_p$, the finite common-prefix depth equals the
information depth of `smallestCommonPadicBall x y`. -/
theorem commonPrefixDepth_toNat_eq_padicBallDepth {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (hxy : x ≠ y) :
    (commonPrefixDepth x y).toNat = padicBallDepth p (smallestCommonPadicBall x y) := by
  rw [commonPrefixDepth_eq_enatVal, enatVal_sub_eq_padicBallDepth hxy, ENat.toNat_natCast]

/-- For distinct $x \ne y$ in $\mathbb{Z}_p$, `smallestCommonPadicBall x y` is the $p$-adic
ball around $x$ of depth `(commonPrefixDepth x y).toNat`. -/
theorem smallestCommonPadicBall_eq_of_commonPrefixDepth {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]}
    (hxy : x ≠ y) :
    smallestCommonPadicBall x y = padicBall p (commonPrefixDepth x y).toNat x := by
  rw [commonPrefixDepth_toNat_eq_padicBallDepth hxy, padicBallDepth_smallestCommonPadicBall,
    smallestCommonPadicBall_def]

end CommonPrefixDepth

section FiniteTruncationPreservation

/-- For $k \le N$, the image of `padicBall p k a` under $\pi_N$ is the depth-$k$ truncated ball
centered at $\pi_N(a)$. -/
theorem truncProj_image_padicBall {p : ℕ} [Fact p.Prime] {N k : ℕ} (hk : k ≤ N) (a : ℤ_[p]) :
    truncProj p N '' padicBall p k a = truncBall p N k (truncProj p N a) := by
  rw [padicBall_def, ← truncProj_preimage_truncBall hk a]
  exact Set.image_preimage_eq _ (truncProj_surjective p N)

/-- Coset form of `PadicLearning.truncProj_image_padicBall`: for $k \le N$, the $\pi_N$-image of
$a + p^k \mathbb{Z}_p$ is the congruence class $\pi_N(a) + p^k(\mathbb{Z}/p^N\mathbb{Z})$. -/
theorem truncProj_image_padicBall_eq_coset {p : ℕ} [Fact p.Prime] {N k : ℕ} (hk : k ≤ N)
    (a : ℤ_[p]) :
    truncProj p N '' padicBall p k a =
      {z : TruncSpace p N |
        ∃ u : TruncSpace p N,
          z.val = (truncProj p N a).val + (p : ZMod (p ^ N)) ^ k * u.val} := by
  rw [truncProj_image_padicBall hk a, truncBall_eq_coset]

/-- For $k \le N$, the preimage under $\pi_N$ of `truncBall p N k (truncProj p N a)` is
`padicBall p k a`. -/
theorem truncProj_preimage_truncBall_eq_padicBall {p : ℕ} [Fact p.Prime] {N k : ℕ} (hk : k ≤ N)
    (a : ℤ_[p]) :
    truncProj p N ⁻¹' truncBall p N k (truncProj p N a) = padicBall p k a := by
  rw [truncProj_preimage_truncBall hk a, padicBall_def]

/-- For $k \le N$, `padicBall p k a` is saturated under $\pi_N$: the preimage of its $\pi_N$-image
recovers `padicBall p k a` exactly. -/
theorem truncProj_preimage_image_padicBall {p : ℕ} [Fact p.Prime] {N k : ℕ} (hk : k ≤ N)
    (a : ℤ_[p]) :
    truncProj p N ⁻¹' (truncProj p N '' padicBall p k a) = padicBall p k a := by
  rw [truncProj_image_padicBall hk a, truncProj_preimage_truncBall_eq_padicBall hk a]

/-- Truncation preservation of inclusions for `PadicLearning.padicBall`: for $k_1, k_2 \le N$,
$\pi_N(B_1) \subseteq \pi_N(B_2)$ if and only if $B_1 \subseteq B_2$. -/
theorem truncProj_preserves_padicBall_subset {p : ℕ} [Fact p.Prime] {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N)
    (hk₂ : k₂ ≤ N) (a₁ a₂ : ℤ_[p]) :
    truncProj p N '' padicBall p k₁ a₁ ⊆ truncProj p N '' padicBall p k₂ a₂ ↔
      padicBall p k₁ a₁ ⊆ padicBall p k₂ a₂ := by
  rw [truncProj_image_padicBall hk₁ a₁, truncProj_image_padicBall hk₂ a₂, padicBall_def,
    padicBall_def, truncProj_image_closedBall_subset_iff hk₁ hk₂ a₁ a₂]

/-- Truncation preservation of strict inclusions for `PadicLearning.padicBall`: for
$k_1, k_2 \le N$, $\pi_N(B_1) \subset \pi_N(B_2)$ if and only if $B_1 \subset B_2$. -/
theorem truncProj_preserves_padicBall_ssubset {p : ℕ} [Fact p.Prime] {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N)
    (hk₂ : k₂ ≤ N) (a₁ a₂ : ℤ_[p]) :
    truncProj p N '' padicBall p k₁ a₁ ⊂ truncProj p N '' padicBall p k₂ a₂ ↔
      padicBall p k₁ a₁ ⊂ padicBall p k₂ a₂ := by
  rw [truncProj_image_padicBall hk₁ a₁, truncProj_image_padicBall hk₂ a₂, padicBall_def,
    padicBall_def, truncProj_image_closedBall_ssubset_iff hk₁ hk₂ a₁ a₂]

/-- Truncation preservation of separations for `PadicLearning.padicBall`: for $k_1, k_2 \le N$,
$\pi_N(B_1)$ and $\pi_N(B_2)$ are disjoint if and only if $B_1$ and $B_2$ are disjoint. -/
theorem truncProj_preserves_padicBall_disjoint {p : ℕ} [Fact p.Prime] {N k₁ k₂ : ℕ}
    (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N) (a₁ a₂ : ℤ_[p]) :
    Disjoint (truncProj p N '' padicBall p k₁ a₁) (truncProj p N '' padicBall p k₂ a₂) ↔
      Disjoint (padicBall p k₁ a₁) (padicBall p k₂ a₂) := by
  rw [truncProj_image_padicBall hk₁ a₁, truncProj_image_padicBall hk₂ a₂, padicBall_def,
    padicBall_def, truncProj_image_closedBall_disjoint_iff hk₁ hk₂ a₁ a₂]

/-- Truncation preservation of equality for `PadicLearning.padicBall`: for $k_1, k_2 \le N$,
$\pi_N(B_1) = \pi_N(B_2)$ if and only if $B_1 = B_2$. -/
theorem truncProj_preserves_padicBall_eq {p : ℕ} [Fact p.Prime] {N k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N)
    (hk₂ : k₂ ≤ N) (a₁ a₂ : ℤ_[p]) :
    truncProj p N '' padicBall p k₁ a₁ = truncProj p N '' padicBall p k₂ a₂ ↔
      padicBall p k₁ a₁ = padicBall p k₂ a₂ := by
  simp only [Set.Subset.antisymm_iff, truncProj_preserves_padicBall_subset hk₁ hk₂,
    truncProj_preserves_padicBall_subset hk₂ hk₁]

/-- Two $p$-adic integers have the same level-$N$ truncation $\pi_N$ if and only if their
common-prefix depth is at least $N$. -/
theorem truncProj_eq_iff_le_commonPrefixDepth {p : ℕ} [Fact p.Prime] (N : ℕ) (x a : ℤ_[p]) :
    truncProj p N x = truncProj p N a ↔ (N : ℕ∞) ≤ commonPrefixDepth x a := by
  rw [truncProj_eq_iff_forall_digit_eq, le_commonPrefixDepth_iff]

/-- For $k \le N$, $\pi_N(x)$ lies in the depth-$k$ ball around $\pi_N(a)$ if and only if
`commonPrefixDepth x a ≥ k`. -/
theorem truncProj_mem_truncBall_iff_le_commonPrefixDepth {p : ℕ} [Fact p.Prime] {N k : ℕ}
    (hk : k ≤ N) (x a : ℤ_[p]) :
    truncProj p N x ∈ truncBall p N k (truncProj p N a) ↔ (k : ℕ∞) ≤ commonPrefixDepth x a := by
  rw [truncProj_mem_truncBall_iff_forall_digit_eq hk, le_commonPrefixDepth_iff]

/-- Every admissible ball $B \subseteq \mathbb{Z}_p$ of depth at most $N$ is saturated under
$\pi_N$. -/
theorem truncProj_preimage_image_of_isPadicBall {p : ℕ} [Fact p.Prime] {N : ℕ} {B : Set ℤ_[p]}
    (hB : IsPadicBall p B) (hdepth : padicBallDepth p B ≤ N) :
    truncProj p N ⁻¹' (truncProj p N '' B) = B := by
  obtain ⟨a, ha⟩ := exists_eq_padicBall_padicBallDepth hB
  rw [ha]
  exact truncProj_preimage_image_padicBall hdepth a

/-- The $\pi_N$-image of any admissible ball in $\mathbb{Z}_p$ of depth at most $N$ belongs to
`PadicLearning.truncBallFamily p N`. -/
theorem truncProj_image_mem_truncBallFamily {p : ℕ} [Fact p.Prime] {N : ℕ} {B : Set ℤ_[p]}
    (hB : IsPadicBall p B) (hdepth : padicBallDepth p B ≤ N) :
    truncProj p N '' B ∈ truncBallFamily p N := by
  obtain ⟨a, ha⟩ := exists_eq_padicBall_padicBallDepth hB
  rw [ha, truncProj_image_padicBall hdepth a]
  exact truncBall_mem_truncBallFamily hdepth (truncProj p N a)

/-- The $\pi_N$-preimage of any ball in `PadicLearning.truncBallFamily p N` is an admissible
ball in $\mathbb{Z}_p$. -/
theorem isPadicBall_preimage_of_mem_truncBallFamily {p : ℕ} [Fact p.Prime] {N : ℕ}
    {C : Set (TruncSpace p N)} (hC : C ∈ truncBallFamily p N) :
    IsPadicBall p (truncProj p N ⁻¹' C) := by
  obtain ⟨k, hk, c, rfl⟩ := mem_truncBallFamily_iff.mp hC
  obtain ⟨a, rfl⟩ := truncProj_surjective p N c
  rw [truncProj_preimage_truncBall_eq_padicBall hk a]
  exact isPadicBall_padicBall p k a

/-- The $\pi_N$-preimage of any ball in `PadicLearning.truncBallFamily p N` has depth at most
$N$. -/
theorem padicBallDepth_preimage_le_of_mem_truncBallFamily {p : ℕ} [Fact p.Prime] {N : ℕ}
    {C : Set (TruncSpace p N)} (hC : C ∈ truncBallFamily p N) :
    padicBallDepth p (truncProj p N ⁻¹' C) ≤ N := by
  obtain ⟨k, hk, c, rfl⟩ := mem_truncBallFamily_iff.mp hC
  obtain ⟨a, rfl⟩ := truncProj_surjective p N c
  rw [truncProj_preimage_truncBall_eq_padicBall hk a, padicBallDepth_padicBall]
  exact hk

/-- $\pi_N$ preserves inclusions between arbitrary admissible balls in $\mathbb{Z}_p$ of depth
at most $N$. -/
theorem truncProj_preserves_subset_of_isPadicBall {p : ℕ} [Fact p.Prime] {N : ℕ}
    {B₁ B₂ : Set ℤ_[p]} (hB₁ : IsPadicBall p B₁) (hd₁ : padicBallDepth p B₁ ≤ N)
    (hB₂ : IsPadicBall p B₂) (hd₂ : padicBallDepth p B₂ ≤ N) :
    truncProj p N '' B₁ ⊆ truncProj p N '' B₂ ↔ B₁ ⊆ B₂ := by
  rw [← (truncProj_surjective p N).preimage_subset_preimage_iff,
    truncProj_preimage_image_of_isPadicBall hB₁ hd₁,
    truncProj_preimage_image_of_isPadicBall hB₂ hd₂]

/-- $\pi_N$ preserves strict inclusions between arbitrary admissible balls in $\mathbb{Z}_p$ of
depth at most $N$. -/
theorem truncProj_preserves_ssubset_of_isPadicBall {p : ℕ} [Fact p.Prime] {N : ℕ}
    {B₁ B₂ : Set ℤ_[p]} (hB₁ : IsPadicBall p B₁) (hd₁ : padicBallDepth p B₁ ≤ N)
    (hB₂ : IsPadicBall p B₂) (hd₂ : padicBallDepth p B₂ ≤ N) :
    truncProj p N '' B₁ ⊂ truncProj p N '' B₂ ↔ B₁ ⊂ B₂ := by
  obtain ⟨k₁, a₁, rfl⟩ := isPadicBall_iff.mp hB₁
  obtain ⟨k₂, a₂, rfl⟩ := isPadicBall_iff.mp hB₂
  rw [padicBallDepth_padicBall] at hd₁ hd₂
  exact truncProj_preserves_padicBall_ssubset hd₁ hd₂ a₁ a₂

/-- $\pi_N$ preserves disjointness between arbitrary admissible balls in $\mathbb{Z}_p$ of depth
at most $N$. -/
theorem truncProj_preserves_disjoint_of_isPadicBall {p : ℕ} [Fact p.Prime] {N : ℕ}
    {B₁ B₂ : Set ℤ_[p]} (hB₁ : IsPadicBall p B₁) (hd₁ : padicBallDepth p B₁ ≤ N)
    (hB₂ : IsPadicBall p B₂) (hd₂ : padicBallDepth p B₂ ≤ N) :
    Disjoint (truncProj p N '' B₁) (truncProj p N '' B₂) ↔ Disjoint B₁ B₂ := by
  obtain ⟨k₁, a₁, rfl⟩ := isPadicBall_iff.mp hB₁
  obtain ⟨k₂, a₂, rfl⟩ := isPadicBall_iff.mp hB₂
  rw [padicBallDepth_padicBall] at hd₁ hd₂
  exact truncProj_preserves_padicBall_disjoint hd₁ hd₂ a₁ a₂

/-- $\pi_N$ preserves equality between arbitrary admissible balls in $\mathbb{Z}_p$ of depth
at most $N$. -/
theorem truncProj_preserves_eq_of_isPadicBall {p : ℕ} [Fact p.Prime] {N : ℕ}
    {B₁ B₂ : Set ℤ_[p]} (hB₁ : IsPadicBall p B₁) (hd₁ : padicBallDepth p B₁ ≤ N)
    (hB₂ : IsPadicBall p B₂) (hd₂ : padicBallDepth p B₂ ≤ N) :
    truncProj p N '' B₁ = truncProj p N '' B₂ ↔ B₁ = B₂ := by
  simp only [Set.Subset.antisymm_iff,
    truncProj_preserves_subset_of_isPadicBall hB₁ hd₁ hB₂ hd₂,
    truncProj_preserves_subset_of_isPadicBall hB₂ hd₂ hB₁ hd₁]

/-- **Rooted ball-hierarchy order isomorphism through level $N$**: the truncation map
$\pi_N : \mathbb{Z}_p \to \mathbb{X}_N$ induces an inclusion-order isomorphism between
admissible $p$-adic balls in $\mathbb{Z}_p$ of depth at most $N$ and `truncBallFamily p N`,
sending $B \mapsto \pi_N(B)$ with inverse $C \mapsto \pi_N^{-1}(C)$. -/
noncomputable def truncBallOrderIso (p N : ℕ) [Fact p.Prime] :
    {B : Set ℤ_[p] // IsPadicBall p B ∧ padicBallDepth p B ≤ N} ≃o
      {C : Set (TruncSpace p N) // C ∈ truncBallFamily p N} where
  toFun B := ⟨truncProj p N '' B.1, truncProj_image_mem_truncBallFamily B.2.1 B.2.2⟩
  invFun C := ⟨truncProj p N ⁻¹' C.1,
    isPadicBall_preimage_of_mem_truncBallFamily C.2,
    padicBallDepth_preimage_le_of_mem_truncBallFamily C.2⟩
  left_inv B := Subtype.ext (truncProj_preimage_image_of_isPadicBall B.2.1 B.2.2)
  right_inv C := Subtype.ext (Set.image_preimage_eq C.1 (truncProj_surjective p N))
  map_rel_iff' {B₁ B₂} :=
    truncProj_preserves_subset_of_isPadicBall B₁.2.1 B₁.2.2 B₂.2.1 B₂.2.2

/-- Underlying set of the image of `B` under `PadicLearning.truncBallOrderIso`. -/
@[simp, grind =]
theorem truncBallOrderIso_apply {p N : ℕ} [Fact p.Prime]
    (B : {B : Set ℤ_[p] // IsPadicBall p B ∧ padicBallDepth p B ≤ N}) :
    ((truncBallOrderIso p N B : Set (TruncSpace p N))) = truncProj p N '' B.1 := rfl

/-- Underlying set of the preimage of `C` under `(PadicLearning.truncBallOrderIso p N).symm`. -/
@[simp, grind =]
theorem truncBallOrderIso_symm_apply {p N : ℕ} [Fact p.Prime]
    (C : {C : Set (TruncSpace p N) // C ∈ truncBallFamily p N}) :
    (((truncBallOrderIso p N).symm C : Set ℤ_[p])) = truncProj p N ⁻¹' C.1 := rfl

/-- `PadicLearning.truncBallOrderIso` preserves disjointness of balls through depth $N$. -/
theorem truncBallOrderIso_disjoint_iff {p N : ℕ} [Fact p.Prime]
    (B₁ B₂ : {B : Set ℤ_[p] // IsPadicBall p B ∧ padicBallDepth p B ≤ N}) :
    Disjoint (truncBallOrderIso p N B₁ : Set (TruncSpace p N))
        (truncBallOrderIso p N B₂ : Set (TruncSpace p N)) ↔
      Disjoint B₁.1 B₂.1 := by
  rw [truncBallOrderIso_apply, truncBallOrderIso_apply]
  exact truncProj_preserves_disjoint_of_isPadicBall B₁.2.1 B₁.2.2 B₂.2.1 B₂.2.2

/-- There are only finitely many admissible $p$-adic balls in $\mathbb{Z}_p$ of depth at most
$N$. -/
theorem finite_isPadicBall_depth_le (p N : ℕ) [Fact p.Prime] :
    Set.Finite {B : Set ℤ_[p] | IsPadicBall p B ∧ padicBallDepth p B ≤ N} := by
  have : Finite {C : Set (TruncSpace p N) // C ∈ truncBallFamily p N} :=
    (finite_truncBallFamily p N).to_subtype
  exact Finite.of_equiv _ (truncBallOrderIso p N).toEquiv.symm

end FiniteTruncationPreservation

section Witnesses

/-- Concrete non-vacuity check on $\mathbb{Z}_2$: `1` has $2$-adic digits `1, 0, 0, ...` and
`-3⁻¹` (`-1 / 3`) has $2$-adic digits `1, 0, 1, 0, ...`, so they agree on indices `< 2` and
disagree at index `2`, giving `commonPrefixDepth = 2` and smallest common ball
`padicBall 2 2 1`. -/
example :
    commonPrefixDepth (1 : ℤ_[2]) (-((3 : ℤ_[2]).inv)) = 2 ∧
      smallestCommonPadicBall (1 : ℤ_[2]) (-((3 : ℤ_[2]).inv)) = padicBall 2 2 1 := by
  have h1_0 : (1 : ℤ_[2]).digit 0 = 1 := by
    rw [PadicInt.digit_zero, show (1 : ℤ_[2]) = ((1 : ℕ) : ℤ_[2]) from rfl,
      PadicInt.appr_natCast]
    decide
  have h1_pos : ∀ j ≥ 1, (1 : ℤ_[2]).digit j = 0 := fun j hj ↦ by
    have hlt1 : 1 < 2 ^ j := Nat.one_lt_pow (by omega) (by decide)
    have hlt2 : 1 < 2 ^ (j + 1) := Nat.one_lt_pow (by omega) (by decide)
    rw [PadicInt.digit_def, show (1 : ℤ_[2]) = ((1 : ℕ) : ℤ_[2]) from rfl,
      PadicInt.appr_natCast, PadicInt.appr_natCast,
      Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.sub_self, Nat.zero_div]
  have hneg_0 : (-((3 : ℤ_[2]).inv)).digit 0 = 1 := by
    simpa using PadicInt.neg_inv_three_two_digit_even 0
  have hneg_1 : (-((3 : ℤ_[2]).inv)).digit 1 = 0 := by
    simpa using PadicInt.neg_inv_three_two_digit_odd 0
  have hneg_2 : (-((3 : ℤ_[2]).inv)).digit 2 = 1 := by
    simpa using PadicInt.neg_inv_three_two_digit_even 1
  have hpref : commonPrefixDepth (1 : ℤ_[2]) (-((3 : ℤ_[2]).inv)) = 2 := by
    rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, commonPrefixDepth_eq_natCast_iff]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · interval_cases j
      · rw [h1_0, hneg_0]
      · rw [h1_pos 1 le_rfl, hneg_1]
    · rw [h1_pos 2 (by omega), hneg_2]
      decide
  have hne : (1 : ℤ_[2]) ≠ -((3 : ℤ_[2]).inv) := by
    intro heq
    have hd := congrArg (fun z : ℤ_[2] ↦ z.digit 2) heq
    rw [h1_pos 2 (by omega), hneg_2] at hd
    omega
  refine ⟨hpref, ?_⟩
  rw [smallestCommonPadicBall_eq_of_commonPrefixDepth hne, hpref]
  rfl

/-- Concrete non-vacuity check on `truncBallOrderIso 2 3`: the balls `padicBall 2 1 0` and
`padicBall 2 1 1` in $\mathbb{Z}_2$ map to disjoint balls in `TruncSpace 2 3`. -/
example :
    Disjoint
      (truncBallOrderIso 2 3 ⟨padicBall 2 1 0, isPadicBall_padicBall 2 1 0, by simp⟩ :
        Set (TruncSpace 2 3))
      (truncBallOrderIso 2 3 ⟨padicBall 2 1 1, isPadicBall_padicBall 2 1 1, by simp⟩ :
        Set (TruncSpace 2 3)) := by
  rw [truncBallOrderIso_disjoint_iff, Set.disjoint_left]
  intro x hx0 hx1
  rw [mem_padicBall_iff_forall_digit_eq] at hx0 hx1
  have h0 : (0 : ℤ_[2]).digit 0 = 0 := PadicInt.zero_digit 0
  have h1 : (1 : ℤ_[2]).digit 0 = 1 := by
    rw [PadicInt.digit_zero, show (1 : ℤ_[2]) = ((1 : ℕ) : ℤ_[2]) from rfl,
      PadicInt.appr_natCast]
    decide
  have e0 := hx0 0 Nat.zero_lt_one
  have e1 := hx1 0 Nat.zero_lt_one
  omega

end Witnesses

end PadicLearning
