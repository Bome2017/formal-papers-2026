module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06016.Exponents

/-!
# Hyperbolic Minima and Successive Exponent Formulas

Formalizes hyperbolic minima of lattices in $\mathbb{R}^d$ (with respect to the supremum norm and
with respect to an arbitrary norm $N$), the hyperbolic regions $\mathcal{H}(\mathbf{x})$ and
$\bar{\mathcal{H}}(\mathbf{x}_k)$, sequences of successive hyperbolic minima, their existence and
invariant uniqueness, and the formulas expressing $\omega(\Lambda)$ and $\bar\omega(\Lambda)$ in
terms of successive hyperbolic minima, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06016.IsHyperbolicMinimum`,
  `Papers.arxiv_2603_06016.IsHyperbolicMinimumWRT`: hyperbolic minima with respect to the
  supremum norm and an arbitrary seminorm.
* `Papers.arxiv_2603_06016.hyperbolicRegion`,
  `Papers.arxiv_2603_06016.extendedHyperbolicRegion`: the regions $\mathcal{H}(\mathbf{x})$
  and $\bar{\mathcal{H}}(\mathbf{x}_k)$, with empty-intersection characterizations.
* `Papers.arxiv_2603_06016.IsSuccessiveHyperbolicMinimaSeq`: successive hyperbolic minima
  sequences, existence (`exists_isSuccessiveHyperbolicMinimaSeq`), invariant uniqueness
  (`eq_invariants`), and linear transport (`map_linearEquiv`).
* `Papers.arxiv_2603_06016.diophantineExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq`,
  `Papers.arxiv_2603_06016.weakUniformExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq`:
  exponent formulas in terms of successive hyperbolic minima.

## Source correspondence

* Section 2, Definitions 2--3, Figure 1, and Equations (1)--(2), lines 226--328 of
  Oleg N. German, *On the spectrum of Diophantine exponents of lattices*, `arXiv:2603.06016v1`.
-/

@[expose] public section

open Filter Set

namespace Papers.arxiv_2603_06016

private theorem seminorm_pos_iff {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : ∀ x, N x = 0 → x = 0) {x : Fin d → ℝ} : 0 < N x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (apply_nonneg N x), Ne]
  exact not_congr ⟨hN x, fun hx ↦ hx ▸ map_zero N⟩

/-! ### Hyperbolic minima and associated regions -/

/-- A nonzero lattice vector $\mathbf{x} \in \Lambda$ is a hyperbolic minimum of $\Lambda$ (with
respect to the supremum norm) if no nonzero $\mathbf{y} \in \Lambda$ satisfies both
$\|\mathbf{y}\| \le \|\mathbf{x}\|$ and $\Pi(\mathbf{y}) < \Pi(\mathbf{x})$. -/
def IsHyperbolicMinimum {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (x : Fin d → ℝ) : Prop :=
  x ∈ Λ ∧ x ≠ 0 ∧ ∀ y ∈ Λ, y ≠ 0 → ¬ (‖y‖ ≤ ‖x‖ ∧ coordGeomMean y < coordGeomMean x)

theorem isHyperbolicMinimum_def {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ)) (x : Fin d → ℝ) :
    IsHyperbolicMinimum Λ x ↔
      x ∈ Λ ∧ x ≠ 0 ∧ ∀ y ∈ Λ, y ≠ 0 → ¬ (‖y‖ ≤ ‖x‖ ∧ coordGeomMean y < coordGeomMean x) :=
  Iff.rfl

/-- A nonzero lattice vector $\mathbf{x} \in \Lambda$ is a hyperbolic minimum of $\Lambda$ with
respect to a seminorm $N$ if no nonzero $\mathbf{y} \in \Lambda$ satisfies both
$N(\mathbf{y}) \le N(\mathbf{x})$ and $\Pi(\mathbf{y}) < \Pi(\mathbf{x})$. -/
def IsHyperbolicMinimumWRT {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (x : Fin d → ℝ) : Prop :=
  x ∈ Λ ∧ x ≠ 0 ∧ ∀ y ∈ Λ, y ≠ 0 → ¬ (N y ≤ N x ∧ coordGeomMean y < coordGeomMean x)

theorem isHyperbolicMinimumWRT_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (x : Fin d → ℝ) :
    IsHyperbolicMinimumWRT N Λ x ↔
      x ∈ Λ ∧ x ≠ 0 ∧ ∀ y ∈ Λ, y ≠ 0 → ¬ (N y ≤ N x ∧ coordGeomMean y < coordGeomMean x) :=
  Iff.rfl

theorem isHyperbolicMinimum_iff_wrt_normSeminorm {d : ℕ} (Λ : Submodule ℤ (Fin d → ℝ))
    (x : Fin d → ℝ) :
    IsHyperbolicMinimum Λ x ↔ IsHyperbolicMinimumWRT (normSeminorm ℝ (Fin d → ℝ)) Λ x :=
  Iff.rfl

theorem IsHyperbolicMinimumWRT.neg {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {Λ : Submodule ℤ (Fin d → ℝ)} {x : Fin d → ℝ} (hx : IsHyperbolicMinimumWRT N Λ x) :
    IsHyperbolicMinimumWRT N Λ (-x) := by
  rcases hx with ⟨hxΛ, hx0, hmin⟩
  refine ⟨Submodule.neg_mem Λ hxΛ, neg_ne_zero.mpr hx0, fun y hyΛ hy0 ↦ ?_⟩
  rw [map_neg_eq_map, coordGeomMean_neg]; exact hmin y hyΛ hy0

@[simp]
theorem isHyperbolicMinimumWRT_neg_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (x : Fin d → ℝ) :
    IsHyperbolicMinimumWRT N Λ (-x) ↔ IsHyperbolicMinimumWRT N Λ x :=
  ⟨fun h ↦ neg_neg x ▸ h.neg, IsHyperbolicMinimumWRT.neg⟩

theorem IsHyperbolicMinimum.neg {d : ℕ} {Λ : Submodule ℤ (Fin d → ℝ)} {x : Fin d → ℝ}
    (hx : IsHyperbolicMinimum Λ x) : IsHyperbolicMinimum Λ (-x) :=
  (isHyperbolicMinimum_iff_wrt_normSeminorm Λ (-x)).mpr
    ((isHyperbolicMinimum_iff_wrt_normSeminorm Λ x).mp hx).neg

/-- If two hyperbolic minima have $N(\mathbf{u}) \le N(\mathbf{v})$, then
$\Pi(\mathbf{v}) \le \Pi(\mathbf{u})$. -/
theorem IsHyperbolicMinimumWRT.coordGeomMean_le_of_seminorm_le {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} {u v : Fin d → ℝ}
    (hu : IsHyperbolicMinimumWRT N Λ u) (hv : IsHyperbolicMinimumWRT N Λ v)
    (hle : N u ≤ N v) : coordGeomMean v ≤ coordGeomMean u := by
  by_contra! hlt; exact hv.2.2 u hu.1 hu.2.1 ⟨hle, hlt⟩

/-- Any two hyperbolic minima with the same $N$-norm have the same coordinate geometric mean. -/
theorem IsHyperbolicMinimumWRT.coordGeomMean_eq_of_seminorm_eq {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} {u v : Fin d → ℝ}
    (hu : IsHyperbolicMinimumWRT N Λ u) (hv : IsHyperbolicMinimumWRT N Λ v)
    (heq : N u = N v) : coordGeomMean u = coordGeomMean v :=
  le_antisymm (hv.coordGeomMean_le_of_seminorm_le hu heq.ge)
    (hu.coordGeomMean_le_of_seminorm_le hv heq.le)

/-- The hyperbolic region $\mathcal{H}(\mathbf{x})$ of vectors $\mathbf{y}$ with
$N(\mathbf{y}) \le N(\mathbf{x})$ and $\Pi(\mathbf{y}) < \Pi(\mathbf{x})$. -/
def hyperbolicRegion {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (x : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  {y : Fin d → ℝ | N y ≤ N x ∧ coordGeomMean y < coordGeomMean x}

@[simp, grind =]
theorem mem_hyperbolicRegion {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)} {x y : Fin d → ℝ} :
    y ∈ hyperbolicRegion N x ↔ N y ≤ N x ∧ coordGeomMean y < coordGeomMean x := Iff.rfl

/-- The extended hyperbolic region $\bar{\mathcal{H}}(\mathbf{x}_k)$ of vectors $\mathbf{y}$
with $N(\mathbf{y}) < N(\mathbf{x}_{k+1})$ and $\Pi(\mathbf{y}) < \Pi(\mathbf{x}_k)$. -/
def extendedHyperbolicRegion {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (x xNext : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {y : Fin d → ℝ | N y < N xNext ∧ coordGeomMean y < coordGeomMean x}

@[simp, grind =]
theorem mem_extendedHyperbolicRegion {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {x xNext y : Fin d → ℝ} :
    y ∈ extendedHyperbolicRegion N x xNext ↔
      N y < N xNext ∧ coordGeomMean y < coordGeomMean x := Iff.rfl

/-- For a nonzero $\mathbf{x} \in \Lambda$ with $\Pi(\mathbf{x}) > 0$ ($d \ge 1$), $\mathbf{x}$ is
a hyperbolic minimum of $\Lambda$ with respect to $N$ if and only if
$\mathcal{H}(\mathbf{x}) \cap \Lambda = \{\mathbf{0}\}$. -/
theorem isHyperbolicMinimumWRT_iff_hyperbolicRegion_inter_eq_singleton_zero {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (Fin d → ℝ)) (Λ : Submodule ℤ (Fin d → ℝ)) {x : Fin d → ℝ}
    (hxΛ : x ∈ Λ) (hx0 : x ≠ 0) (hpos : 0 < coordGeomMean x) :
    IsHyperbolicMinimumWRT N Λ x ↔ hyperbolicRegion N x ∩ (Λ : Set (Fin d → ℝ)) = {0} := by
  have h0_mem : (0 : Fin d → ℝ) ∈ hyperbolicRegion N x ∩ (Λ : Set (Fin d → ℝ)) :=
    ⟨⟨by simp [apply_nonneg N x], by simpa [coordGeomMean_zero hd] using hpos⟩, zero_mem Λ⟩
  constructor
  · intro hx
    refine Set.Subset.antisymm (fun y ⟨hyH, hyΛ⟩ ↦ ?_) (Set.singleton_subset_iff.mpr h0_mem)
    by_contra hy0; exact hx.2.2 y hyΛ hy0 hyH
  · intro heq
    refine ⟨hxΛ, hx0, fun y hyΛ hy0 hyH ↦ hy0 ?_⟩
    exact Set.mem_singleton_iff.mp (heq ▸ ⟨hyH, hyΛ⟩)

/-- Every nonempty bounded lattice shell contains a hyperbolic minimum attaining
`irrationalityMeasureWRT N Λ t`. -/
theorem exists_isHyperbolicMinimumWRT_eq_irrationalityMeasureWRT {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (hN : ∀ v, N v = 0 → v = 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] {t : ℝ}
    (hne : {x : Fin d → ℝ | x ∈ Λ ∧ 0 < N x ∧ N x ≤ t}.Nonempty) :
    ∃ x : Fin d → ℝ, IsHyperbolicMinimumWRT N Λ x ∧ N x ≤ t ∧
      coordGeomMean x = irrationalityMeasureWRT N Λ t := by
  obtain ⟨x, hxΛ, hxpos, hxle, hxeq⟩ :=
    exists_mem_eq_irrationalityMeasureWRT_of_nonempty N hN Λ hne
  refine ⟨x, ⟨hxΛ, (seminorm_pos_iff hN).mp hxpos, fun y hyΛ hy0 ⟨hyN, hylt⟩ ↦ ?_⟩, hxle, hxeq⟩
  have hle : irrationalityMeasureWRT N Λ t ≤ coordGeomMean y :=
    irrationalityMeasureWRT_le_of_mem hyΛ ((seminorm_pos_iff hN).mpr hy0) (hyN.trans hxle)
  linarith

/-- Below any nonzero lattice vector $\mathbf{y} \in \Lambda$ in a discrete lattice, there exists a
hyperbolic minimum $\mathbf{z}$ with $N(\mathbf{z}) \le N(\mathbf{y})$ and
$\Pi(\mathbf{z}) \le \Pi(\mathbf{y})$. -/
theorem exists_isHyperbolicMinimumWRT_le {d : ℕ}
    (N : Seminorm ℝ (Fin d → ℝ)) (hN : ∀ v, N v = 0 → v = 0)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] {y : Fin d → ℝ}
    (hyΛ : y ∈ Λ) (hy0 : y ≠ 0) :
    ∃ z : Fin d → ℝ, IsHyperbolicMinimumWRT N Λ z ∧ N z ≤ N y ∧
      coordGeomMean z ≤ coordGeomMean y := by
  have hypos : 0 < N y := (seminorm_pos_iff hN).mpr hy0
  obtain ⟨z, hzmin, hzN, hzeq⟩ := exists_isHyperbolicMinimumWRT_eq_irrationalityMeasureWRT N hN Λ
    ⟨y, hyΛ, hypos, le_rfl⟩
  exact ⟨z, hzmin, hzN, hzeq.trans_le (irrationalityMeasureWRT_le_of_mem hyΛ hypos le_rfl)⟩

/-! ### Successive hyperbolic minima sequences and exponent formulas -/

/-- A sequence $(\mathbf{x}_k)_{k \in \mathbb{N}}$ of vectors in $\Lambda$ is a sequence of
successive hyperbolic minima with respect to $N$ if each $\mathbf{x}_k$ is a hyperbolic minimum,
$k \mapsto N(\mathbf{x}_k)$ is strictly increasing, and every hyperbolic minimum of $\Lambda$
shares its $(N, \Pi)$-invariants with some $\mathbf{x}_k$. -/
def IsSuccessiveHyperbolicMinimaSeq {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (x : ℕ → Fin d → ℝ) : Prop :=
  (∀ k, IsHyperbolicMinimumWRT N Λ (x k)) ∧
  StrictMono (fun k ↦ N (x k)) ∧
  (∀ y, IsHyperbolicMinimumWRT N Λ y →
    ∃ k, N y = N (x k) ∧ coordGeomMean y = coordGeomMean (x k))

theorem isSuccessiveHyperbolicMinimaSeq_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ))
    (Λ : Submodule ℤ (Fin d → ℝ)) (x : ℕ → Fin d → ℝ) :
    IsSuccessiveHyperbolicMinimaSeq N Λ x ↔
      (∀ k, IsHyperbolicMinimumWRT N Λ (x k)) ∧
      StrictMono (fun k ↦ N (x k)) ∧
      (∀ y, IsHyperbolicMinimumWRT N Λ y →
        ∃ k, N y = N (x k) ∧ coordGeomMean y = coordGeomMean (x k)) := Iff.rfl

private theorem tendsto_seminorm_atTop_of_strictMono {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    (hN : ∀ v, N v = 0 → v = 0) {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {x : ℕ → Fin d → ℝ} (hxΛ : ∀ k, x k ∈ Λ) (hmono : StrictMono (fun k ↦ N (x k))) :
    Tendsto (fun k ↦ N (x k)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hfin_val : (N '' {z : Fin d → ℝ | z ∈ Λ ∧ N z ≤ B}).Finite :=
    (finite_mem_and_seminorm_le N hN Λ B).image N
  have hfin_idx : {k : ℕ | N (x k) ≤ B}.Finite := by
    refine Set.Finite.of_finite_image (f := fun k ↦ N (x k)) ?_ hmono.injective.injOn
    refine hfin_val.subset ?_
    rintro r ⟨k, hk, rfl⟩
    exact ⟨x k, ⟨hxΛ k, hk⟩, rfl⟩
  obtain ⟨K, hK⟩ := hfin_idx.bddAbove
  refine ⟨K + 1, fun k hk ↦ ?_⟩
  by_contra! hlt
  have hkle : k ≤ K := hK hlt.le
  omega

/-- Along any sequence of successive hyperbolic minima in a discrete lattice, the norms
$N(\mathbf{x}_k)$ tend to $+\infty$. -/
theorem IsSuccessiveHyperbolicMinimaSeq.tendsto_seminorm_atTop {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {x : ℕ → Fin d → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) :
    Tendsto (fun k ↦ N (x k)) Filter.atTop Filter.atTop :=
  tendsto_seminorm_atTop_of_strictMono hN (fun k ↦ (hx.1 k).1) hx.2.1

/-- Along any sequence of successive hyperbolic minima, the coordinate geometric means
$\Pi(\mathbf{x}_k)$ form an antitone sequence. -/
theorem IsSuccessiveHyperbolicMinimaSeq.antitone_coordGeomMean {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} {x : ℕ → Fin d → ℝ}
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) :
    Antitone (fun k ↦ coordGeomMean (x k)) := fun _ _ hij ↦
  (hx.1 _).coordGeomMean_le_of_seminorm_le (hx.1 _) (hx.2.1.monotone hij)

/-- The initial term $\mathbf{x}_0$ of a successive hyperbolic minima sequence attains the minimum
$N$-norm among all nonzero vectors of $\Lambda$. -/
theorem IsSuccessiveHyperbolicMinimaSeq.seminorm_zero_le {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {x : ℕ → Fin d → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) {y : Fin d → ℝ} (hyΛ : y ∈ Λ) (hy0 : y ≠ 0) :
    N (x 0) ≤ N y := by
  obtain ⟨z, hzmin, hzN, -⟩ := exists_isHyperbolicMinimumWRT_le N hN Λ hyΛ hy0
  obtain ⟨k, hzk, -⟩ := hx.2.2 z hzmin
  exact (hx.2.1.monotone (Nat.zero_le k)).trans (hzk.symm.trans_le hzN)

/-- Every nonzero $\mathbf{y} \in \Lambda$ with $N(\mathbf{y}) < N(\mathbf{x}_{k+1})$ satisfies
$\Pi(\mathbf{x}_k) \le \Pi(\mathbf{y})$. -/
theorem IsSuccessiveHyperbolicMinimaSeq.coordGeomMean_le_of_seminorm_lt_succ {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {x : ℕ → Fin d → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) (k : ℕ) {y : Fin d → ℝ}
    (hyΛ : y ∈ Λ) (hy0 : y ≠ 0) (hyN : N y < N (x (k + 1))) :
    coordGeomMean (x k) ≤ coordGeomMean y := by
  obtain ⟨z, hzmin, hzN, hzmean⟩ := exists_isHyperbolicMinimumWRT_le N hN Λ hyΛ hy0
  obtain ⟨m, hzmN, hzmMean⟩ := hx.2.2 z hzmin
  have hmlt : m < k + 1 := hx.2.1.lt_iff_lt.mp (hzmN.symm.trans_le hzN |>.trans_lt hyN)
  calc coordGeomMean (x k) ≤ coordGeomMean (x m) :=
        hx.antitone_coordGeomMean (Nat.lt_succ_iff.mp hmlt)
    _ = coordGeomMean z := hzmMean.symm
    _ ≤ coordGeomMean y := hzmean

/-- The extended hyperbolic region $\bar{\mathcal{H}}(\mathbf{x}_k)$ meets $\Lambda$ only at the
origin whenever $\Pi$ is positive on nonzero lattice vectors ($d \ge 1$). -/
theorem IsSuccessiveHyperbolicMinimaSeq.extendedHyperbolicRegion_inter_eq_singleton_zero
    {d : ℕ} (hd : 1 ≤ d) {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)}
    [DiscreteTopology Λ] {x : ℕ → Fin d → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hpos : ∀ v ∈ Λ, v ≠ 0 → 0 < coordGeomMean v)
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) (k : ℕ) :
    extendedHyperbolicRegion N (x k) (x (k + 1)) ∩ (Λ : Set (Fin d → ℝ)) = {0} := by
  have h0_mem : (0 : Fin d → ℝ) ∈
      extendedHyperbolicRegion N (x k) (x (k + 1)) ∩ (Λ : Set (Fin d → ℝ)) :=
    ⟨⟨by rw [map_zero]; exact (seminorm_pos_iff hN).mpr (hx.1 (k + 1)).2.1,
      by rw [coordGeomMean_zero hd]; exact hpos (x k) (hx.1 k).1 (hx.1 k).2.1⟩, zero_mem Λ⟩
  refine Set.Subset.antisymm (fun y ⟨⟨hyN, hyMean⟩, hyΛ⟩ ↦ ?_)
    (Set.singleton_subset_iff.mpr h0_mem)
  by_contra hy0
  exact not_le_of_gt hyMean (hx.coordGeomMean_le_of_seminorm_lt_succ hN k hyΛ hy0 hyN)

/-- On each interval $[N(\mathbf{x}_k), N(\mathbf{x}_{k+1}))$, the irrationality measure
`irrationalityMeasureWRT N Λ` is constant and equal to $\Pi(\mathbf{x}_k)$. -/
theorem IsSuccessiveHyperbolicMinimaSeq.irrationalityMeasureWRT_eq_coordGeomMean {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {x : ℕ → Fin d → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) (k : ℕ) {t : ℝ}
    (ht_lo : N (x k) ≤ t) (ht_hi : t < N (x (k + 1))) :
    irrationalityMeasureWRT N Λ t = coordGeomMean (x k) := by
  have hxk_pos : 0 < N (x k) := (seminorm_pos_iff hN).mpr (hx.1 k).2.1
  refine le_antisymm (irrationalityMeasureWRT_le_of_mem (hx.1 k).1 hxk_pos ht_lo) ?_
  refine le_csInf (Set.Nonempty.image coordGeomMean ⟨x k, (hx.1 k).1, hxk_pos, ht_lo⟩) ?_
  rintro _ ⟨y, ⟨hyΛ, hypos, hyle⟩, rfl⟩
  exact hx.coordGeomMean_le_of_seminorm_lt_succ hN k hyΛ ((seminorm_pos_iff hN).mp hypos)
    (hyle.trans_lt ht_hi)

/-- Any two sequences of successive hyperbolic minima of $(\Lambda, N)$ have identical sequences of
norms and coordinate geometric means. -/
theorem IsSuccessiveHyperbolicMinimaSeq.eq_invariants {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} {x x' : ℕ → Fin d → ℝ}
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x)
    (hx' : IsSuccessiveHyperbolicMinimaSeq N Λ x') (k : ℕ) :
    N (x k) = N (x' k) ∧ coordGeomMean (x k) = coordGeomMean (x' k) := by
  classical
  choose f hfN hfMean using fun n ↦ hx'.2.2 (x n) (hx.1 n)
  choose g hgN _ using fun m ↦ hx.2.2 (x' m) (hx'.1 m)
  have hf_mono : StrictMono f := fun i j hij ↦
    hx'.2.1.lt_iff_lt.mp ((hfN i).symm.trans_lt ((hx.2.1 hij).trans_eq (hfN j)))
  have hg_mono : StrictMono g := fun i j hij ↦
    hx.2.1.lt_iff_lt.mp ((hgN i).symm.trans_lt ((hx'.2.1 hij).trans_eq (hgN j)))
  have hgf : ∀ n, g (f n) = n := fun n ↦ hx.2.1.injective ((hgN (f n)).symm.trans (hfN n).symm)
  have hfk : f k = k := le_antisymm ((hg_mono.id_le (f k)).trans_eq (hgf k)) (hf_mono.id_le k)
  exact ⟨(hfN k).trans (congrArg (fun m ↦ N (x' m)) hfk),
    (hfMean k).trans (congrArg (fun m ↦ coordGeomMean (x' m)) hfk)⟩

/-- Linear transport of a sequence of successive hyperbolic minima under any linear equivalence
preserving `coordGeomMean`. -/
theorem IsSuccessiveHyperbolicMinimaSeq.map_linearEquiv {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} {x : ℕ → Fin d → ℝ}
    (T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ)) (hT : ∀ v, coordGeomMean (T v) = coordGeomMean v)
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) :
    IsSuccessiveHyperbolicMinimaSeq (N.comp T.symm.toLinearMap)
      (Λ.map (T.toLinearMap.restrictScalars ℤ)) (fun k ↦ T (x k)) := by
  have hiff : ∀ v, IsHyperbolicMinimumWRT (N.comp T.symm.toLinearMap)
      (Λ.map (T.toLinearMap.restrictScalars ℤ)) (T v) ↔ IsHyperbolicMinimumWRT N Λ v := by
    intro v; constructor
    · rintro ⟨⟨w, hwΛ, hwT⟩, hv0, hmin⟩
      have hw : w = v := T.injective hwT; subst hw
      refine ⟨hwΛ, fun h0 ↦ hv0 (by simp [h0]), fun y hyΛ hy0 ⟨hyN, hyMean⟩ ↦ ?_⟩
      refine hmin (T y) ⟨y, hyΛ, rfl⟩ (fun h0 ↦ hy0 (T.injective (by simpa using h0)))
        ⟨by simpa using hyN, by simpa [hT] using hyMean⟩
    · rintro ⟨hvΛ, hv0, hmin⟩
      refine ⟨⟨v, hvΛ, rfl⟩, fun h0 ↦ hv0 (T.injective (by simpa using h0)),
        fun y hy hy0 ⟨hyN, hyMean⟩ ↦ ?_⟩
      rcases hy with ⟨w, hwΛ, rfl⟩
      refine hmin w hwΛ (fun h0 ↦ hy0 (by simp [h0]))
        ⟨by simpa using hyN, by simpa [hT] using hyMean⟩
  refine ⟨fun k ↦ (hiff (x k)).mpr (hx.1 k), fun i j hij ↦ by simpa using hx.2.1 hij,
    fun y hy ↦ ?_⟩
  have hsymm : IsHyperbolicMinimumWRT N Λ (T.symm y) :=
    (hiff (T.symm y)).mp (by simpa using hy)
  obtain ⟨k, hkN, hkMean⟩ := hx.2.2 (T.symm y) hsymm
  refine ⟨k, by simpa using hkN, ?_⟩
  calc coordGeomMean y = coordGeomMean (T (T.symm y)) := by simp
    _ = coordGeomMean (T.symm y) := hT (T.symm y)
    _ = coordGeomMean (x k) := hkMean
    _ = coordGeomMean (T (x k)) := (hT (x k)).symm

/-- If $\Pi(\cdot)$ is strictly positive on nonzero points of a full-rank lattice $\Lambda$
($d \ge 1$) and attains arbitrarily small values on $\Lambda \setminus \{\mathbf{0}\}$, then
$\Lambda$ admits an infinite sequence of successive hyperbolic minima with respect to $N$. -/
theorem exists_isSuccessiveHyperbolicMinimaSeq {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : ∀ v, N v = 0 → v = 0)
    (hpos : ∀ v ∈ Λ, v ≠ 0 → 0 < coordGeomMean v)
    (hsmall : ∀ ε > 0, ∃ v ∈ Λ, v ≠ 0 ∧ coordGeomMean v < ε) :
    ∃ x : ℕ → Fin d → ℝ, IsSuccessiveHyperbolicMinimaSeq N Λ x := by
  classical
  let M : Set (Fin d → ℝ) := {y : Fin d → ℝ | IsHyperbolicMinimumWRT N Λ y}
  obtain ⟨v₀, hv₀Λ, hv₀0⟩ := exists_ne_zero_mem_of_isZLattice hd Λ
  obtain ⟨y₀, hy₀M, -, -⟩ := exists_isHyperbolicMinimumWRT_le N hN Λ hv₀Λ hv₀0
  have hM₀_fin : {y : Fin d → ℝ | y ∈ M ∧ N y ≤ N y₀}.Finite :=
    (finite_mem_and_seminorm_le N hN Λ (N y₀)).subset fun _ hy ↦ ⟨hy.1.1, hy.2⟩
  obtain ⟨x₀, ⟨hx₀M, -⟩, hx₀min⟩ :=
    Set.exists_min_image {y : Fin d → ℝ | y ∈ M ∧ N y ≤ N y₀} N hM₀_fin ⟨y₀, hy₀M, le_rfl⟩
  have hx₀_le : ∀ y ∈ M, N x₀ ≤ N y := fun y hyM ↦ by
    by_cases hle : N y ≤ N y₀
    · exact hx₀min y ⟨hyM, hle⟩
    · exact (hx₀min y₀ ⟨hy₀M, le_rfl⟩).trans (le_of_not_ge hle)
  have hnext : ∀ B : ℝ, ∃ z ∈ M, B < N z ∧ ∀ y ∈ M, B < N y → N z ≤ N y := by
    intro B
    let SB : Set (Fin d → ℝ) := {z : Fin d → ℝ | z ∈ Λ ∧ z ≠ 0 ∧ N z ≤ B}
    have hSB_fin : SB.Finite :=
      (finite_mem_and_seminorm_le N hN Λ B).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩
    have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ SB, ε ≤ coordGeomMean z := by
      rcases SB.eq_empty_or_nonempty with hempty | hne
      · exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hempty] at hz⟩
      · obtain ⟨w, hwSB, hwmin⟩ := Set.exists_min_image SB coordGeomMean hSB_fin hne
        exact ⟨coordGeomMean w, hpos w hwSB.1 hwSB.2.1, hwmin⟩
    obtain ⟨ε, hεpos, hεle⟩ := hε
    obtain ⟨v, hvΛ, hv0, hvlt⟩ := hsmall ε hεpos
    obtain ⟨z₁, hz₁M, -, hz₁mean⟩ := exists_isHyperbolicMinimumWRT_le N hN Λ hvΛ hv0
    have hz₁B : B < N z₁ := by by_contra! hle; linarith [hεle z₁ ⟨hz₁M.1, hz₁M.2.1, hle⟩]
    let MB : Set (Fin d → ℝ) := {y : Fin d → ℝ | y ∈ M ∧ B < N y ∧ N y ≤ N z₁}
    have hMB_fin : MB.Finite :=
      (finite_mem_and_seminorm_le N hN Λ (N z₁)).subset fun _ hy ↦ ⟨hy.1.1, hy.2.2⟩
    obtain ⟨z, ⟨hzM, hzB, -⟩, hzmin⟩ := Set.exists_min_image MB N hMB_fin ⟨z₁, hz₁M, hz₁B, le_rfl⟩
    refine ⟨z, hzM, hzB, fun y hyM hyB ↦ ?_⟩
    by_cases hle : N y ≤ N z₁
    · exact hzmin y ⟨hyM, hyB, hle⟩
    · exact (hzmin z₁ ⟨hz₁M, hz₁B, le_rfl⟩).trans (le_of_not_ge hle)
  choose nextFn hnextM hnext_gt hnext_min using hnext
  let x : ℕ → Fin d → ℝ := fun k ↦ Nat.rec x₀ (fun _ prev ↦ nextFn (N prev)) k
  have hxM : ∀ k, x k ∈ M := fun k ↦ by
    induction k with | zero => exact hx₀M | succ _ _ => exact hnextM _
  have hx_mono : StrictMono (fun k ↦ N (x k)) :=
    strictMono_nat_of_lt_succ fun k ↦ hnext_gt (N (x k))
  have hx_tendsto : Tendsto (fun k ↦ N (x k)) Filter.atTop Filter.atTop :=
    tendsto_seminorm_atTop_of_strictMono hN (fun k ↦ (hxM k).1) hx_mono
  refine ⟨x, hxM, hx_mono, fun y hyM ↦ ?_⟩
  have hex_gt : ∃ m : ℕ, N y < N (x m) :=
    ((Filter.tendsto_atTop_atTop.mp hx_tendsto) (N y + 1)).imp fun m hm ↦ by linarith [hm m le_rfl]
  let m := Nat.find hex_gt
  have hm_spec : N y < N (x m) := Nat.find_spec hex_gt
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    have h0 : N y < N (x 0) := by simpa [hm_zero] using hm_spec
    have hle0 : N (x 0) ≤ N y := hx₀_le y hyM
    linarith
  let k := m - 1
  have hmk : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hkle : N (x k) ≤ N y := le_of_not_gt (Nat.find_min hex_gt (by omega))
  have hyeq : N y = N (x k) := le_antisymm (by
    by_contra! hgt
    have hge : N (x (k + 1)) ≤ N y := hnext_min (N (x k)) y hyM hgt
    rw [hmk] at hge; linarith) hkle
  exact ⟨k, hyeq, hyM.coordGeomMean_eq_of_seminorm_eq (hxM k) hyeq⟩

private theorem exists_index_seminorm_interval {d : ℕ} {N : Seminorm ℝ (Fin d → ℝ)}
    {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ] {x : ℕ → Fin d → ℝ}
    (hN : ∀ v, N v = 0 → v = 0) (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x)
    {t : ℝ} (ht : N (x 0) ≤ t) :
    ∃ k : ℕ, N (x k) ≤ t ∧ t < N (x (k + 1)) := by
  classical
  have hex : ∃ m : ℕ, t < N (x m) :=
    ((Filter.tendsto_atTop_atTop.mp (hx.tendsto_seminorm_atTop hN)) (t + 1)).imp
      fun m hm ↦ by linarith [hm m le_rfl]
  let m := Nat.find hex
  have hm_spec : t < N (x m) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    have h0 : t < N (x 0) := by simpa [hm_zero] using hm_spec
    linarith
  refine ⟨m - 1, le_of_not_gt (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)), ?_⟩
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  rwa [hm1]

private theorem ereal_coe_le_of_forall_lt {γ : ℝ} {M : EReal}
    (h : ∀ δ : ℝ, δ < γ → (δ : EReal) ≤ M) : (γ : EReal) ≤ M := by
  by_contra! hlt
  induction M using EReal.rec with
  | bot => exact not_le_of_gt (EReal.bot_lt_coe (γ - 1)) (h (γ - 1) (by linarith))
  | coe m =>
    have hm : m < γ := EReal.coe_lt_coe_iff.mp hlt
    have hmid := EReal.coe_le_coe_iff.mp (h ((m + γ) / 2) (by linarith))
    linarith
  | top => exact not_top_lt hlt

/-- Formula expressing $\omega(\Lambda)$ in terms of a sequence of successive hyperbolic minima:
$\Pi(\mathbf{x}_k) \le N(\mathbf{x}_k)^{-\gamma}$ cofinally. -/
theorem diophantineExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {x : ℕ → Fin d → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) :
    diophantineExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        ∀ K : ℕ, ∃ k ≥ K, coordGeomMean (x k) ≤ (N (x k)) ^ (-γ)}) := by
  rw [diophantineExponent_eq_sSup_irrationalityMeasureWRT N hN Λ]
  let R₁ : Set ℝ := {γ : ℝ | ∀ K : ℕ, ∃ k ≥ K, coordGeomMean (x k) ≤ (N (x k)) ^ (-γ)}
  have htendsto := hx.tendsto_seminorm_atTop hN
  have hneg_mem_R₁ : ∀ δ : ℝ, δ < 0 → δ ∈ R₁ := fun δ hδ K ↦ by
    have hrpow_tendsto : Tendsto (fun k ↦ (N (x k)) ^ (-δ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (neg_pos.mpr hδ)).comp htendsto
    obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_tendsto) (coordGeomMean (x 0))
    exact ⟨max K K₁, le_max_left K K₁,
      (hx.antitone_coordGeomMean (Nat.zero_le _)).trans (hK₁ _ (le_max_right K K₁))⟩
  have hzero_le_RHS : (0 : EReal) ≤ sSup ((fun γ : ℝ ↦ (γ : EReal)) '' R₁) :=
    ereal_coe_le_of_forall_lt fun δ hδ ↦ le_sSup ⟨δ, hneg_mem_R₁ δ hδ, rfl⟩
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine ereal_coe_le_of_forall_lt fun δ hδ ↦ ?_
    by_cases hδ0 : δ ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hδ0).trans hzero_le_RHS
    · push Not at hδ0
      have hγpos : 0 < γ := hδ0.trans hδ
      refine le_sSup ⟨δ, fun K ↦ ?_, rfl⟩
      rw [Set.mem_ofPred_eq, liminf_rpow_mul_irrationalityMeasureWRT_lt_top_iff] at hγ
      obtain ⟨C, _, hfreq⟩ := hγ
      have hrpow_tendsto : Tendsto (fun n ↦ (N (x n)) ^ (γ - δ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hδ)).comp htendsto
      obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_tendsto) C
      let K₂ := max K K₁
      obtain ⟨t, ht, htle⟩ := hfreq (N (x K₂))
      have ht0 : N (x 0) ≤ t := (hx.2.1.monotone (Nat.zero_le K₂)).trans ht
      obtain ⟨k, htk_lo, htk_hi⟩ := exists_index_seminorm_interval hN hx ht0
      have hk_ge_K₂ : K₂ ≤ k := Nat.lt_succ_iff.mp (hx.2.1.lt_iff_lt.mp (ht.trans_lt htk_hi))
      have hk_pos : 0 < N (x k) := (seminorm_pos_iff hN).mpr (hx.1 k).2.1
      have hpsi : irrationalityMeasureWRT N Λ t = coordGeomMean (x k) :=
        hx.irrationalityMeasureWRT_eq_coordGeomMean hN k htk_lo htk_hi
      have hprod_le : (N (x k)) ^ γ * coordGeomMean (x k) ≤ (N (x k)) ^ (γ - δ) := by
        calc (N (x k)) ^ γ * coordGeomMean (x k) ≤ t ^ γ * coordGeomMean (x k) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk_pos.le htk_lo hγpos.le)
                (coordGeomMean_nonneg _)
          _ = t ^ γ * irrationalityMeasureWRT N Λ t := by rw [hpsi]
          _ ≤ C := htle
          _ ≤ (N (x k)) ^ (γ - δ) := hK₁ k ((le_max_right K K₁).trans hk_ge_K₂)
      refine ⟨k, (le_max_left K K₁).trans hk_ge_K₂, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hk_pos.le (-γ))
      have h1 : (N (x k)) ^ (-γ) * ((N (x k)) ^ γ * coordGeomMean (x k)) = coordGeomMean (x k) := by
        rw [← mul_assoc, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have h2 : (N (x k)) ^ (-γ) * (N (x k)) ^ (γ - δ) = (N (x k)) ^ (-δ) := by
        rw [← Real.rpow_add hk_pos]; ring_nf
      rwa [h1, h2] at hmul
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_irrationalityMeasureWRT_lt_top_iff]
    refine ⟨1, zero_lt_one, fun T ↦ ?_⟩
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp htendsto) T
    obtain ⟨k, hkK, hkle⟩ := hγ K
    let t : ℝ := N (x k)
    have ht_pos : 0 < t := (seminorm_pos_iff hN).mpr (hx.1 k).2.1
    have hpsi : irrationalityMeasureWRT N Λ t = coordGeomMean (x k) :=
      hx.irrationalityMeasureWRT_eq_coordGeomMean hN k le_rfl (hx.2.1 (Nat.lt_succ_self k))
    refine ⟨t, hK k hkK, ?_⟩
    calc t ^ γ * irrationalityMeasureWRT N Λ t = t ^ γ * coordGeomMean (x k) := by rw [hpsi]
      _ ≤ t ^ γ * t ^ (-γ) := mul_le_mul_of_nonneg_left hkle (Real.rpow_nonneg ht_pos.le γ)
      _ = 1 := by rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]

/-- Formula expressing $\bar\omega(\Lambda)$ in terms of a sequence of successive hyperbolic
minima: $\Pi(\mathbf{x}_k) \le N(\mathbf{x}_{k+1})^{-\gamma}$ eventually. -/
theorem weakUniformExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq {d : ℕ}
    {N : Seminorm ℝ (Fin d → ℝ)} {Λ : Submodule ℤ (Fin d → ℝ)} [DiscreteTopology Λ]
    {x : ℕ → Fin d → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveHyperbolicMinimaSeq N Λ x) :
    weakUniformExponent Λ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        ∃ K : ℕ, ∀ k ≥ K, coordGeomMean (x k) ≤ (N (x (k + 1))) ^ (-γ)}) := by
  rw [weakUniformExponent_eq_sSup_irrationalityMeasureWRT N hN Λ]
  let S₂ : Set ℝ := {γ : ℝ |
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * irrationalityMeasureWRT N Λ t))
      Filter.atTop < ⊤}
  let R₂ : Set ℝ := {γ : ℝ | ∃ K : ℕ, ∀ k ≥ K, coordGeomMean (x k) ≤ (N (x (k + 1))) ^ (-γ)}
  have htendsto := hx.tendsto_seminorm_atTop hN
  have hneg_mem_R₂ : ∀ δ : ℝ, δ < 0 → δ ∈ R₂ := fun δ hδ ↦ by
    have hrpow_tendsto : Tendsto (fun k ↦ (N (x k)) ^ (-δ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (neg_pos.mpr hδ)).comp htendsto
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_tendsto) (coordGeomMean (x 0))
    exact ⟨K, fun k hk ↦ (hx.antitone_coordGeomMean (Nat.zero_le k)).trans (hK (k + 1) (by omega))⟩
  have hzero_le_RHS : (0 : EReal) ≤ sSup ((fun γ : ℝ ↦ (γ : EReal)) '' R₂) :=
    ereal_coe_le_of_forall_lt fun δ hδ ↦ le_sSup ⟨δ, hneg_mem_R₂ δ hδ, rfl⟩
  have hzero_mem_S₂ : (0 : ℝ) ∈ S₂ := by
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_irrationalityMeasureWRT_lt_top_iff]
    have hx0_pos : 0 < N (x 0) := (seminorm_pos_iff hN).mpr (hx.1 0).2.1
    refine ⟨coordGeomMean (x 0) + 1, add_pos_of_nonneg_of_pos (coordGeomMean_nonneg _) zero_lt_one,
      N (x 0), fun t ht ↦ ?_⟩
    have hle := irrationalityMeasureWRT_le_of_mem (hx.1 0).1 hx0_pos ht
    rw [Real.rpow_zero, one_mul]; linarith
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine ereal_coe_le_of_forall_lt fun δ hδ ↦ ?_
    by_cases hδ0 : δ ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hδ0).trans hzero_le_RHS
    · push Not at hδ0
      have hγpos : 0 < γ := hδ0.trans hδ
      refine le_sSup ⟨δ, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, limsup_rpow_mul_irrationalityMeasureWRT_lt_top_iff] at hγ
      obtain ⟨C, _, T, hT⟩ := hγ
      obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp htendsto) T
      have hrpow_tendsto : Tendsto (fun n ↦ (N (x n)) ^ (γ - δ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hδ)).comp htendsto
      obtain ⟨K₂, hK₂⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_tendsto) (2 ^ γ * C)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hk₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
      have hk₂ : K₂ ≤ k + 1 := ((le_max_right K₁ K₂).trans hk).trans (Nat.le_succ k)
      have hxk1_pos : 0 < N (x (k + 1)) := (seminorm_pos_iff hN).mpr (hx.1 (k + 1)).2.1
      let t : ℝ := max (N (x k)) (N (x (k + 1)) / 2)
      have ht_lo : N (x k) ≤ t := le_max_left _ _
      have ht_hi : t < N (x (k + 1)) :=
        max_lt (hx.2.1 (Nat.lt_succ_self k)) (half_lt_self hxk1_pos)
      have hpsi : irrationalityMeasureWRT N Λ t = coordGeomMean (x k) :=
        hx.irrationalityMeasureWRT_eq_coordGeomMean hN k ht_lo ht_hi
      have hhalf_rpow : (N (x (k + 1))) ^ γ / 2 ^ γ ≤ t ^ γ := by
        rw [← Real.div_rpow hxk1_pos.le zero_le_two]
        exact Real.rpow_le_rpow (by positivity) (le_max_right _ _) hγpos.le
      have hdiv : ((N (x (k + 1))) ^ γ / 2 ^ γ) * coordGeomMean (x k) ≤ C := by
        calc ((N (x (k + 1))) ^ γ / 2 ^ γ) * coordGeomMean (x k)
            ≤ t ^ γ * coordGeomMean (x k) :=
              mul_le_mul_of_nonneg_right hhalf_rpow (coordGeomMean_nonneg _)
          _ = t ^ γ * irrationalityMeasureWRT N Λ t := by rw [hpsi]
          _ ≤ C := hT t ((hK₁ k hk₁).trans ht_lo)
      have hmul2 : (N (x (k + 1))) ^ γ * coordGeomMean (x k) ≤ 2 ^ γ * C := by
        have h2pos : (0 : ℝ) < 2 ^ γ := by positivity
        calc (N (x (k + 1))) ^ γ * coordGeomMean (x k)
            = 2 ^ γ * (((N (x (k + 1))) ^ γ / 2 ^ γ) * coordGeomMean (x k)) := by
              field_simp [h2pos.ne']
          _ ≤ 2 ^ γ * C := mul_le_mul_of_nonneg_left hdiv h2pos.le
      have hprod_le : (N (x (k + 1))) ^ γ * coordGeomMean (x k) ≤ (N (x (k + 1))) ^ (γ - δ) :=
        hmul2.trans (hK₂ (k + 1) hk₂)
      have hmul := mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hxk1_pos.le (-γ))
      have h1 : (N (x (k + 1))) ^ (-γ) * ((N (x (k + 1))) ^ γ * coordGeomMean (x k)) =
          coordGeomMean (x k) := by
        rw [← mul_assoc, ← Real.rpow_add hxk1_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have h2 : (N (x (k + 1))) ^ (-γ) * (N (x (k + 1))) ^ (γ - δ) = (N (x (k + 1))) ^ (-δ) := by
        rw [← Real.rpow_add hxk1_pos]; ring_nf
      rwa [h1, h2] at hmul
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    by_cases hγ0 : γ ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hγ0).trans (le_sSup ⟨0, hzero_mem_S₂, rfl⟩)
    · push Not at hγ0
      refine le_sSup ⟨γ, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, limsup_rpow_mul_irrationalityMeasureWRT_lt_top_iff]
      obtain ⟨K, hK⟩ := hγ
      refine ⟨1, zero_lt_one, N (x K), fun t ht ↦ ?_⟩
      have ht0 : N (x 0) ≤ t := (hx.2.1.monotone (Nat.zero_le K)).trans ht
      obtain ⟨k, htk_lo, htk_hi⟩ := exists_index_seminorm_interval hN hx ht0
      have hk_ge : K ≤ k := Nat.lt_succ_iff.mp (hx.2.1.lt_iff_lt.mp (ht.trans_lt htk_hi))
      have hxk1_pos : 0 < N (x (k + 1)) := (seminorm_pos_iff hN).mpr (hx.1 (k + 1)).2.1
      have ht_pos : 0 < t := lt_of_lt_of_le ((seminorm_pos_iff hN).mpr (hx.1 0).2.1) ht0
      have hpsi : irrationalityMeasureWRT N Λ t = coordGeomMean (x k) :=
        hx.irrationalityMeasureWRT_eq_coordGeomMean hN k htk_lo htk_hi
      calc t ^ γ * irrationalityMeasureWRT N Λ t = t ^ γ * coordGeomMean (x k) := by rw [hpsi]
        _ ≤ (N (x (k + 1))) ^ γ * (N (x (k + 1))) ^ (-γ) :=
            mul_le_mul (Real.rpow_le_rpow ht_pos.le htk_hi.le hγ0.le) (hK k hk_ge)
              (coordGeomMean_nonneg _) (Real.rpow_nonneg hxk1_pos.le γ)
        _ = 1 := by rw [← Real.rpow_add hxk1_pos, add_neg_cancel, Real.rpow_zero]

/-- Combined existence and exponent formulas for full-rank lattices ($d \ge 1$) on which $\Pi$
never vanishes away from $\mathbf{0}$ and attains arbitrarily small values. -/
theorem exists_isSuccessiveHyperbolicMinimaSeq_and_exponents {d : ℕ} (hd : 1 ≤ d)
    (Λ : Submodule ℤ (Fin d → ℝ)) [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    {N : Seminorm ℝ (Fin d → ℝ)} (hN : ∀ v, N v = 0 → v = 0)
    (hpos : ∀ v ∈ Λ, v ≠ 0 → 0 < coordGeomMean v)
    (hsmall : ∀ ε > 0, ∃ v ∈ Λ, v ≠ 0 ∧ coordGeomMean v < ε) :
    ∃ x : ℕ → Fin d → ℝ,
      IsSuccessiveHyperbolicMinimaSeq N Λ x ∧
      diophantineExponent Λ =
        sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
          ∀ K : ℕ, ∃ k ≥ K, coordGeomMean (x k) ≤ (N (x k)) ^ (-γ)}) ∧
      weakUniformExponent Λ =
        sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
          ∃ K : ℕ, ∀ k ≥ K, coordGeomMean (x k) ≤ (N (x (k + 1))) ^ (-γ)}) := by
  obtain ⟨x, hx⟩ := exists_isSuccessiveHyperbolicMinimaSeq hd Λ hN hpos hsmall
  exact ⟨x, hx, diophantineExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq hN hx,
    weakUniformExponent_eq_sSup_of_isSuccessiveHyperbolicMinimaSeq hN hx⟩

end Papers.arxiv_2603_06016
