module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, "Optimization Workshop Notes
   for Mathematical Programming with Equilibrium Constraints (MPECs): Verification of MPEC
   Hypotheses", arXiv:2604.20988, https://arxiv.org/abs/2604.20988. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20988.Basic
public import Papers.arxiv_2604_20988.OptimalityAndReduction
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import PaperLib.Optimization.NonlinearProgramming.AbadieCQ
import PaperLib.Optimization.VariationalAnalysis.TangentConeCalculus

/-!
# Polyhedral Geometry and Geometric Exactness for AVI-Constrained MPECs

This module establishes the polyhedral geometry, Fourier–Motzkin projection, exact KKT
equivalences, piecewise polyhedral decomposition, and main geometric exactness and sufficiency
theorems for affine variational inequality constrained MPECs (MPAECs), using only standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2604_20988.IsPolyhedralSet.isClosed`,
  `Papers.arxiv_2604_20988.IsPolyhedralSet.convex`,
  `Papers.arxiv_2604_20988.IsPolyhedralSet.inter`,
  `Papers.arxiv_2604_20988.IsPolyhedralSet.image_fst`,
  `Papers.arxiv_2604_20988.IsPolyhedralSet.image_fst_pi`,
  `Papers.arxiv_2604_20988.posTangentConeAt_of_isPolyhedralSet`: polyhedral closure, convexity,
  finite intersections, Fourier–Motzkin elimination, and polyhedral Bouligand tangent cones.
- `Papers.arxiv_2604_20988.isVariationalInequalitySol_polyhedral_iff_exists_kkt`,
  `Papers.arxiv_2604_20988.isVariationalInequalitySol_aviCriticalCone_iff_exists_kkt`: full KKT
  equivalences for lower-level polyhedral AVIs and linearized critical-cone AVIs.
- `Papers.arxiv_2604_20988.aviMpecFeasibleSet_eq_iUnion_polyhedral`,
  `Papers.arxiv_2604_20988.exists_nhds_sub_mem_posTangentConeAt_aviMpec`: piecewise polyhedral
  decomposition of the AVI-MPEC feasible set and local tangent-cone inclusion.
- `Papers.arxiv_2604_20988.posTangentConeAt_aviMpecFeasibleSet_eq_linearizedCone`: geometric
  exactness in the AVI case (Proposition 2.1).
- `Papers.arxiv_2604_20988.isLocalMinOn_of_stationary_of_pseudoconvexOn_aviMpec`: sufficiency of
  stationarity for local minimality under pseudoconvexity (Proposition 2.2).
- `Papers.arxiv_2604_20988.exists_witness_polyhedral_aviMpec_props`: non-degenerate concrete
  witness inhabiting all hypotheses of Propositions 2.1 and 2.2.

## Source correspondence

- `ch4.tex`: `\label{eq:mpaec}`,
  Proposition 2.1 (line 709), Proposition 2.2 (line 738).

## Formalization notes

None.
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2604_20988

/-! ### 1. Polyhedral Sets, Fourier–Motzkin Elimination, and Polyhedral Tangent Cones -/

section PolyhedralAPI

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem isPolyhedralSet_of_finite {ι : Type*} [Finite ι]
    (L : ι → StrongDual ℝ E) (c : ι → ℝ) :
    IsPolyhedralSet {z : E | ∀ i, L i z ≤ c i} := by
  have := Fintype.ofFinite ι
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k ↦ L (e.symm k), fun k ↦ c (e.symm k), ?_⟩
  ext z
  exact ⟨fun h k ↦ h (e.symm k), fun h i ↦ by simpa using h (e i)⟩

/-- Every polyhedral set is closed. -/
theorem IsPolyhedralSet.isClosed {S : Set E} (hS : IsPolyhedralSet S) : IsClosed S := by
  rcases hS with ⟨p, L, c, rfl⟩
  have heq : {z : E | ∀ k : Fin p, L k z ≤ c k} = ⋂ k : Fin p, {z : E | L k z ≤ c k} := by
    ext z; simp
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_le (L k).continuous continuous_const

/-- Every polyhedral set is convex. -/
theorem IsPolyhedralSet.convex {S : Set E} (hS : IsPolyhedralSet S) : Convex ℝ S := by
  rcases hS with ⟨p, L, c, rfl⟩
  intro x hx y hy a b ha hb hab k
  have hval : L k (a • x + b • y) = a * L k x + b * L k y := by
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [hval]
  calc a * L k x + b * L k y
    _ ≤ a * c k + b * c k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx k) ha) (mul_le_mul_of_nonneg_left (hy k) hb)
    _ = c k := by rw [← add_mul, hab, one_mul]

/-- The preimage of a polyhedral set under a continuous linear map is polyhedral. -/
private theorem IsPolyhedralSet.preimage_clm (T : E →L[ℝ] F) {S : Set F}
    (hS : IsPolyhedralSet S) : IsPolyhedralSet (T ⁻¹' S) := by
  rcases hS with ⟨p, L, c, rfl⟩
  exact ⟨p, fun k ↦ (L k).comp T, c, rfl⟩

/-- The intersection of two polyhedral sets is polyhedral. -/
theorem IsPolyhedralSet.inter {S T : Set E} (hS : IsPolyhedralSet S) (hT : IsPolyhedralSet T) :
    IsPolyhedralSet (S ∩ T) := by
  rcases hS with ⟨p₁, L₁, c₁, rfl⟩
  rcases hT with ⟨p₂, L₂, c₂, rfl⟩
  have heq : {z : E | ∀ k, L₁ k z ≤ c₁ k} ∩ {z : E | ∀ k, L₂ k z ≤ c₂ k} =
      {z : E | ∀ k : Fin p₁ ⊕ Fin p₂, Sum.elim L₁ L₂ k z ≤ Sum.elim c₁ c₂ k} := by
    ext z
    simp [Sum.forall]
  rw [heq]
  exact isPolyhedralSet_of_finite (Sum.elim L₁ L₂) (Sum.elim c₁ c₂)

/-- **Fourier–Motzkin elimination** of one real coordinate: the projection onto `E` of a polyhedral
subset of `E × ℝ` is polyhedral. -/
theorem IsPolyhedralSet.image_fst {S : Set (E × ℝ)} (hS : IsPolyhedralSet S) :
    IsPolyhedralSet (Prod.fst '' S) := by
  classical
  rcases hS with ⟨p, L, c, rfl⟩
  let A : Fin p → StrongDual ℝ E := fun k ↦ (L k).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let a : Fin p → ℝ := fun k ↦ L k (0, 1)
  have hL_split : ∀ k (x : E) (t : ℝ), L k (x, t) = A k x + a k * t := fun k x t ↦ by
    have hpt : (x, t) = (x, (0 : ℝ)) + t • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    rw [hpt, map_add, map_smul, smul_eq_mul, mul_comm]
    rfl
  let I0 : Finset (Fin p) := Finset.univ.filter fun k ↦ a k = 0
  let Ip : Finset (Fin p) := Finset.univ.filter fun k ↦ 0 < a k
  let Im : Finset (Fin p) := Finset.univ.filter fun k ↦ a k < 0
  let ι := {k : Fin p // k ∈ I0} ⊕ ({i : Fin p // i ∈ Ip} × {j : Fin p // j ∈ Im})
  let L' : ι → StrongDual ℝ E := Sum.elim
    (fun k ↦ A k.1)
    (fun ij ↦ (-a ij.2.1) • A ij.1.1 + a ij.1.1 • A ij.2.1)
  let c' : ι → ℝ := Sum.elim
    (fun k ↦ c k.1)
    (fun ij ↦ (-a ij.2.1) * c ij.1.1 + a ij.1.1 * c ij.2.1)
  suffices hEq : Prod.fst '' {z : E × ℝ | ∀ k, L k z ≤ c k} =
    {x : E | ∀ idx : ι, L' idx x ≤ c' idx} by
    rw [hEq]
    exact isPolyhedralSet_of_finite L' c'
  ext x
  constructor
  · rintro ⟨⟨x, t⟩, hxt, rfl⟩ idx
    cases idx with
    | inl k =>
      have hk0 : a k.1 = 0 := (Finset.mem_filter.mp k.2).2
      have h := hxt k.1
      rw [hL_split, hk0, zero_mul, add_zero] at h
      exact h
    | inr ij =>
      have hip : 0 < a ij.1.1 := (Finset.mem_filter.mp ij.1.2).2
      have him : a ij.2.1 < 0 := (Finset.mem_filter.mp ij.2.2).2
      have hi := hxt ij.1.1
      have hj := hxt ij.2.1
      rw [hL_split] at hi hj
      change (-a ij.2.1) * A ij.1.1 x + a ij.1.1 * A ij.2.1 x ≤
        (-a ij.2.1) * c ij.1.1 + a ij.1.1 * c ij.2.1
      nlinarith
  · intro hx
    have hpair : ∀ i ∈ Ip, ∀ j ∈ Im, (c j - A j x) / a j ≤ (c i - A i x) / a i := by
      intro i hi j hj
      have hip : 0 < a i := (Finset.mem_filter.mp hi).2
      have him : a j < 0 := (Finset.mem_filter.mp hj).2
      have hcomb := hx (Sum.inr (⟨i, hi⟩, ⟨j, hj⟩))
      change (-a j) * A i x + a i * A j x ≤ (-a j) * c i + a i * c j at hcomb
      have hden : 0 < a i * (-a j) := mul_pos hip (neg_pos.mpr him)
      have h1 : (c j - A j x) / a j ≤ (c i - A i x) / a i ↔
          ((c j - A j x) / a j) * (a i * (-a j)) ≤ ((c i - A i x) / a i) * (a i * (-a j)) :=
        (mul_le_mul_iff_left₀ hden).symm
      rw [h1]
      have hlhs : ((c j - A j x) / a j) * (a i * (-a j)) = a i * (A j x - c j) := by
        field_simp [him.ne]
        ring
      have hrhs : ((c i - A i x) / a i) * (a i * (-a j)) = (-a j) * (c i - A i x) := by
        field_simp [hip.ne']
      rw [hlhs, hrhs]
      linarith
    have hex_t : ∃ t : ℝ, (∀ i ∈ Ip, t ≤ (c i - A i x) / a i) ∧
        (∀ j ∈ Im, (c j - A j x) / a j ≤ t) := by
      by_cases hIp : Ip.Nonempty
      · refine ⟨Ip.inf' hIp (fun i ↦ (c i - A i x) / a i), fun i hi ↦ Finset.inf'_le _ hi,
          fun j hj ↦ (Finset.le_inf'_iff hIp _).mpr fun i hi ↦ hpair i hi j hj⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hIp
        by_cases hIm : Im.Nonempty
        · refine ⟨Im.sup' hIm (fun j ↦ (c j - A j x) / a j), fun i hi ↦ by simp [hIp] at hi,
            fun j hj ↦ Finset.le_sup' (f := fun j ↦ (c j - A j x) / a j) hj⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hIm
          exact ⟨0, fun i hi ↦ by simp [hIp] at hi, fun j hj ↦ by simp [hIm] at hj⟩
    rcases hex_t with ⟨t, ht_ub, ht_lb⟩
    refine ⟨(x, t), fun k ↦ ?_, rfl⟩
    rw [hL_split]
    rcases lt_trichotomy (a k) 0 with hneg | hzero | hpos
    · have hk : k ∈ Im := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hneg⟩
      have hle := ht_lb k hk
      have hmul := mul_le_mul_of_nonpos_left hle hneg.le
      rw [mul_div_cancel₀ _ hneg.ne] at hmul
      linarith
    · have hk : k ∈ I0 := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hzero⟩
      have h0 := hx (Sum.inl ⟨k, hk⟩)
      change A k x ≤ c k at h0
      rw [hzero, zero_mul, add_zero]
      exact h0
    · have hk : k ∈ Ip := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩
      have hle := ht_ub k hk
      have hmul := mul_le_mul_of_nonneg_left hle hpos.le
      rw [mul_div_cancel₀ _ hpos.ne'] at hmul
      linarith

/-- **Multi-variable Fourier–Motzkin elimination**: the projection onto `E` of a polyhedral
subset of `E × (Fin ℓ → ℝ)` is polyhedral. -/
theorem IsPolyhedralSet.image_fst_pi :
    ∀ {ℓ : ℕ} {S : Set (E × (Fin ℓ → ℝ))}, IsPolyhedralSet S → IsPolyhedralSet (Prod.fst '' S)
  | 0, S, hS => by
    have hEq : Prod.fst '' S = (ContinuousLinearMap.inl ℝ E (Fin 0 → ℝ)) ⁻¹' S := by
      ext x
      constructor
      · rintro ⟨⟨x', y⟩, hxy, rfl⟩
        have hy : y = 0 := Subsingleton.elim y 0
        simpa [hy] using hxy
      · intro hx
        exact ⟨(x, 0), hx, rfl⟩
    rw [hEq]
    exact hS.preimage_clm (ContinuousLinearMap.inl ℝ E (Fin 0 → ℝ))
  | ℓ + 1, S, hS => by
    let consCLM : (Fin ℓ → ℝ) × ℝ →L[ℝ] (Fin (ℓ + 1) → ℝ) :=
      ContinuousLinearMap.pi fun i ↦
        Fin.cases (ContinuousLinearMap.snd ℝ (Fin ℓ → ℝ) ℝ)
          (fun j ↦ (ContinuousLinearMap.proj (R := ℝ) j).comp
            (ContinuousLinearMap.fst ℝ (Fin ℓ → ℝ) ℝ)) i
    let Φ : (E × (Fin ℓ → ℝ)) × ℝ →L[ℝ] E × (Fin (ℓ + 1) → ℝ) :=
      ((ContinuousLinearMap.fst ℝ E (Fin ℓ → ℝ)).comp
          (ContinuousLinearMap.fst ℝ (E × (Fin ℓ → ℝ)) ℝ)).prod
        (consCLM.comp
          (((ContinuousLinearMap.snd ℝ E (Fin ℓ → ℝ)).comp
              (ContinuousLinearMap.fst ℝ (E × (Fin ℓ → ℝ)) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (E × (Fin ℓ → ℝ)) ℝ)))
    have hΦ : ∀ (x : E) (v : Fin ℓ → ℝ) (t : ℝ), Φ ((x, v), t) = (x, Fin.cons t v) := by
      intro x v t
      ext i
      · rfl
      · refine Fin.cases rfl (fun _ ↦ rfl) i
    have hproj1 : IsPolyhedralSet (Prod.fst '' (Φ ⁻¹' S)) :=
      (hS.preimage_clm Φ).image_fst
    have hproj2 : IsPolyhedralSet (Prod.fst '' (Prod.fst '' (Φ ⁻¹' S))) :=
      IsPolyhedralSet.image_fst_pi hproj1
    have hEq : Prod.fst '' (Prod.fst '' (Φ ⁻¹' S)) = Prod.fst '' S := by
      ext x
      constructor
      · rintro ⟨_, ⟨⟨⟨x, v⟩, t⟩, hmem, rfl⟩, rfl⟩
        rw [mem_preimage, hΦ] at hmem
        exact ⟨(x, Fin.cons t v), hmem, rfl⟩
      · rintro ⟨⟨x', w⟩, hw, rfl⟩
        refine ⟨(x', Fin.tail w), ⟨((x', Fin.tail w), w 0), ?_, rfl⟩, rfl⟩
        rw [mem_preimage, hΦ, Fin.cons_self_tail]
        exact hw
    rwa [hEq] at hproj2

/-- **Polyhedral tangent cone characterization**: for `S = {z | ∀ k : Fin p, L k z ≤ c k}` and
`zBar ∈ S`, a direction `d` belongs to `posTangentConeAt S zBar` if and only if `L k d ≤ 0` for
every active inequality `L k zBar = c k`, and equivalently if and only if `zBar + t • d ∈ S` for
some `t > 0`. -/
theorem posTangentConeAt_of_isPolyhedralSet {p : ℕ} (L : Fin p → StrongDual ℝ E) (c : Fin p → ℝ)
    {zBar d : E} (hz : zBar ∈ {z : E | ∀ k, L k z ≤ c k}) :
    (d ∈ posTangentConeAt {z : E | ∀ k, L k z ≤ c k} zBar ↔
      ∀ k, L k zBar = c k → L k d ≤ 0) ∧
    (d ∈ posTangentConeAt {z : E | ∀ k, L k z ≤ c k} zBar ↔
      ∃ t > (0 : ℝ), zBar + t • d ∈ {z : E | ∀ k, L k z ≤ c k}) := by
  classical
  set S : Set E := {z : E | ∀ k, L k z ≤ c k}
  have hSpoly : IsPolyhedralSet S := ⟨p, L, c, rfl⟩
  have h1 : d ∈ posTangentConeAt S zBar → ∀ k, L k zBar = c k → L k d ≤ 0 := by
    intro hd k hk
    rcases VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos.mp hd with
      ⟨h, w, hh_pos, _, hw_lim, hw_mem⟩
    have hle : ∀ n, L k (w n) ≤ 0 := fun n ↦ by
      have hmem := hw_mem n k
      rw [map_add, map_smul, smul_eq_mul, hk] at hmem
      have hmul : h n * L k (w n) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hmul (hh_pos n)
    exact le_of_tendsto ((L k).continuous.tendsto d |>.comp hw_lim) (Eventually.of_forall hle)
  have h2 : (∀ k, L k zBar = c k → L k d ≤ 0) → ∃ t > (0 : ℝ), zBar + t • d ∈ S := by
    intro hact
    let B : Finset (Fin p) := Finset.univ.filter fun k ↦ 0 < L k d
    have hex : ∃ t > (0 : ℝ), ∀ k ∈ B, t ≤ (c k - L k zBar) / L k d := by
      by_cases hB : B.Nonempty
      · refine ⟨B.inf' hB (fun k ↦ (c k - L k zBar) / L k d), ?_, fun k hk ↦ Finset.inf'_le _ hk⟩
        rw [gt_iff_lt, Finset.lt_inf'_iff]
        intro k hk
        have hpos : 0 < L k d := (Finset.mem_filter.mp hk).2
        have hne : L k zBar ≠ c k := fun heq ↦ not_le.mpr hpos (hact k heq)
        have hlt : L k zBar < c k := lt_of_le_of_ne (hz k) hne
        exact div_pos (sub_pos.mpr hlt) hpos
      · rw [Finset.not_nonempty_iff_eq_empty] at hB
        exact ⟨1, zero_lt_one, fun k hk ↦ by simp [hB] at hk⟩
    rcases hex with ⟨t, ht_pos, ht_le⟩
    refine ⟨t, ht_pos, fun k ↦ ?_⟩
    rw [map_add, map_smul, smul_eq_mul]
    by_cases hpos : 0 < L k d
    · have hkB : k ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hpos⟩
      have hmul := mul_le_mul_of_nonneg_right (ht_le k hkB) hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      linarith
    · have hle0 : L k d ≤ 0 := le_of_not_gt hpos
      have hmul : t * L k d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hle0
      linarith [hz k]
  have h3 : (∃ t > (0 : ℝ), zBar + t • d ∈ S) → d ∈ posTangentConeAt S zBar := by
    rintro ⟨t, ht_pos, hmem⟩
    have hsub : (zBar + t • d) - zBar ∈ posTangentConeAt S zBar :=
      VariationalAnalysis.sub_mem_posTangentConeAt_of_convex hSpoly.convex hz hmem
    rw [add_sub_cancel_left] at hsub
    have hsmul := VariationalAnalysis.smul_mem_posTangentConeAt hsub (inv_nonneg.mpr ht_pos.le)
    rwa [smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul] at hsmul
  exact ⟨⟨h1, fun h ↦ h3 (h2 h)⟩, ⟨fun h ↦ h2 (h1 h), h3⟩⟩

/-- For any polyhedral set `S` and `zBar ∈ S`, `d ∈ posTangentConeAt S zBar` iff `zBar + t • d ∈ S`
for some `t > 0`. -/
theorem IsPolyhedralSet.mem_posTangentConeAt_iff_exists_pos {S : Set E} (hS : IsPolyhedralSet S)
    {zBar d : E} (hz : zBar ∈ S) :
    d ∈ posTangentConeAt S zBar ↔ ∃ t > (0 : ℝ), zBar + t • d ∈ S := by
  rcases hS with ⟨p, L, c, rfl⟩
  exact (posTangentConeAt_of_isPolyhedralSet L c hz).2

end PolyhedralAPI

/-! ### 2. Full Polyhedral AVI and Critical-Cone KKT Equivalences -/

section PolyhedralAVIKKTEquiv

private noncomputable def matrixRowCLM {m ℓ : ℕ} (E : Matrix (Fin ℓ) (Fin m) ℝ) (i : Fin ℓ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin m)) :=
  InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) (WithLp.toLp 2 (E i))

private theorem matrixRowCLM_apply {m ℓ : ℕ} (E : Matrix (Fin ℓ) (Fin m) ℝ) (i : Fin ℓ)
    (w : EuclideanSpace ℝ (Fin m)) :
    matrixRowCLM E i w = (Matrix.mulVec E w.ofLp) i := by
  change inner ℝ (WithLp.toLp 2 (E i)) w = (Matrix.mulVec E w.ofLp) i
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private theorem gradient_affineRow {m ℓ : ℕ} (E : Matrix (Fin ℓ) (Fin m) ℝ) (i : Fin ℓ)
    (c : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ∇ (fun w : EuclideanSpace ℝ (Fin m) ↦ (Matrix.mulVec E w.ofLp) i + c) y =
      WithLp.toLp 2 (E i) := by
  have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦ (Matrix.mulVec E w.ofLp) i + c) =
      fun w ↦ matrixRowCLM E i w + c := funext fun w ↦ by rw [matrixRowCLM_apply]
  rw [heq]
  have hf : HasFDerivAt (fun w ↦ matrixRowCLM E i w + c) (matrixRowCLM E i) y :=
    (matrixRowCLM E i).hasFDerivAt.add_const c
  exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient

private theorem sum_smul_row_eq_mulVec_transpose {m ℓ : ℕ}
    (E : Matrix (Fin ℓ) (Fin m) ℝ) (lam : Fin ℓ → ℝ) :
    (∑ i : Fin ℓ, lam i • WithLp.toLp 2 (E i)) =
      WithLp.toLp 2 (Matrix.mulVec E.transpose lam) := by
  ext j
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- **Full polyhedral AVI KKT equivalence**: `y` solves the lower-level affine variational
inequality `VI(P x + Q · + q, {y' | D x + E y' + b ≤ 0})` if and only if the lower-level KKT
multiplier set `aviLowerMultiplierSet D E b P Q q x y` is nonempty. -/
theorem isVariationalInequalitySol_polyhedral_iff_exists_kkt {n m ℓ : ℕ}
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    GameTheory.IsVariationalInequalitySol (aviLowerConstraintSet D E b x)
        (aviLowerMap P Q q x) y ↔
      (aviLowerMultiplierSet D E b P Q q x y).Nonempty := by
  by_cases hy : y ∈ aviLowerConstraintSet D E b x
  · let g : Fin ℓ → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun i w ↦ (Matrix.mulVec D x.ofLp + Matrix.mulVec E w.ofLp + b) i
    let h : Fin 0 → EuclideanSpace ℝ (Fin m) → ℝ := Fin.elim0
    let c₁ : Fin ℓ → ℝ := fun i ↦ (Matrix.mulVec D x.ofLp) i + b i
    have hg_aff : ∀ i w, g i w = matrixRowCLM E i w + c₁ i := fun i w ↦ by
      simp only [g, c₁, Pi.add_apply, matrixRowCLM_apply]
      ring
    have hh_aff : ∀ j : Fin 0, ∀ w, h j w = (0 : StrongDual ℝ _) w + 0 := fun j ↦ Fin.elim0 j
    have hK : aviLowerConstraintSet D E b x =
        {w | (∀ i, g i w ≤ 0) ∧ (∀ j : Fin 0, h j w = 0)} := by
      ext w
      exact ⟨fun hw ↦ ⟨hw, fun j ↦ Fin.elim0 j⟩, fun hw ↦ hw.1⟩
    have hconv : Convex ℝ (aviLowerConstraintSet D E b x) := by
      rw [hK]
      exact Optimization.convex_upperConstraintSet_of_affine g h hg_aff hh_aff
    have hg_diff : ∀ i, DifferentiableAt ℝ (g i) y := fun i ↦ by
      have heq : g i = fun w ↦ matrixRowCLM E i w + c₁ i := funext (hg_aff i)
      rw [heq]
      exact ((matrixRowCLM E i).hasFDerivAt.add_const (c₁ i)).differentiableAt
    have hh_diff : ∀ j : Fin 0, DifferentiableAt ℝ (h j) y := fun j ↦ Fin.elim0 j
    have hacq : (⟨fun _ ↦ 0, h, fun i w ↦ -g i w⟩ :
        Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin m)) (Fin 0) (Fin ℓ)).HasACQ y :=
      Optimization.hasACQ_upper_of_affine g h hg_aff hh_aff (hK ▸ hy)
    have hgrad : ∀ i, ∇ (g i) y = WithLp.toLp 2 (E i) := fun i ↦ by
      have heq : g i = fun w ↦ (Matrix.mulVec E w.ofLp) i + c₁ i := funext fun w ↦ by
        simp only [g, c₁, Pi.add_apply]
        ring
      rw [heq]
      exact gradient_affineRow E i (c₁ i) y
    have hmap_eq : aviLowerMap P Q q x y =
        WithLp.toLp 2 (Matrix.mulVec P x.ofLp + Matrix.mulVec Q y.ofLp + q) := rfl
    rw [Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_eq_of_hasACQ
      g h hK hconv hy hg_diff hh_diff hacq]
    constructor
    · rintro ⟨lam, _, hnn, hcomp, hstat⟩
      refine ⟨lam, hnn, hy, ?_, hcomp⟩
      simp only [hgrad, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        sum_smul_row_eq_mulVec_transpose] at hstat
      rw [hmap_eq] at hstat
      have h0 : WithLp.toLp 2 (Matrix.mulVec P x.ofLp + Matrix.mulVec Q y.ofLp + q +
          Matrix.mulVec E.transpose lam) = (0 : EuclideanSpace ℝ (Fin m)) := by
        simpa [← WithLp.toLp_add] using hstat
      exact congrArg WithLp.ofLp h0
    · rintro ⟨lam, hnn, _, hstat, hcomp⟩
      refine ⟨lam, Fin.elim0, hnn, hcomp, ?_⟩
      simp only [hgrad, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
        sum_smul_row_eq_mulVec_transpose]
      rw [hmap_eq, ← WithLp.toLp_add, hstat]
      rfl
  · constructor
    · intro hsol
      exact False.elim (hy hsol.1)
    · rintro ⟨lam, hlam⟩
      exact False.elim (hy hlam.2.1)

/-- **Critical-cone AVI KKT equivalence**: at a primal-dual feasible complementary triple
`(x, y, lam)`, a direction `dy` solves the linearized affine variational inequality over
`aviCriticalCone D E b x y lam dx` if and only if there exists a multiplier direction
`dlam : Fin ℓ → ℝ` satisfying the linearized stationarity and directional complementarity
conditions. -/
theorem isVariationalInequalitySol_aviCriticalCone_iff_exists_kkt {n m ℓ : ℕ}
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m))
    (lam : Fin ℓ → ℝ) (dx : EuclideanSpace ℝ (Fin n)) (dy : EuclideanSpace ℝ (Fin m))
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hfeas : ∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i ≤ 0)
    (hcomp : ∀ i, lam i * (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i = 0) :
    GameTheory.IsVariationalInequalitySol (aviCriticalCone D E b x y lam dx)
        (fun w ↦ WithLp.toLp 2 (Matrix.mulVec P dx.ofLp + Matrix.mulVec Q w.ofLp)) dy ↔
      ∃ dlam : Fin ℓ → ℝ,
        Matrix.mulVec P dx.ofLp + Matrix.mulVec Q dy.ofLp + Matrix.mulVec E.transpose dlam = 0 ∧
        (∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i < 0 → dlam i = 0) ∧
        (∀ i, 0 < lam i → (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i = 0) ∧
        (∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i = 0 → lam i = 0 →
          (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i ≤ 0 ∧
          0 ≤ dlam i ∧
          dlam i * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i = 0) := by
  classical
  by_cases hdy : dy ∈ aviCriticalCone D E b x y lam dx
  · let ιIneq := {i : Fin ℓ //
      (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i = 0 ∧ lam i = 0}
    let ιEq := {i : Fin ℓ // 0 < lam i}
    let g : ιIneq → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun i w ↦ (Matrix.mulVec D dx.ofLp + Matrix.mulVec E w.ofLp) i.1
    let h : ιEq → EuclideanSpace ℝ (Fin m) → ℝ :=
      fun j w ↦ (Matrix.mulVec D dx.ofLp + Matrix.mulVec E w.ofLp) j.1
    let cIneq : ιIneq → ℝ := fun i ↦ (Matrix.mulVec D dx.ofLp) i.1
    let cEq : ιEq → ℝ := fun j ↦ (Matrix.mulVec D dx.ofLp) j.1
    have hg_aff : ∀ i w, g i w = matrixRowCLM E i.1 w + cIneq i := fun i w ↦ by
      simp only [g, cIneq, Pi.add_apply, matrixRowCLM_apply]
      ring
    have hh_aff : ∀ j w, h j w = matrixRowCLM E j.1 w + cEq j := fun j w ↦ by
      simp only [h, cEq, Pi.add_apply, matrixRowCLM_apply]
      ring
    have hK : aviCriticalCone D E b x y lam dx =
        {w | (∀ i : ιIneq, g i w ≤ 0) ∧ (∀ j : ιEq, h j w = 0)} := by
      ext w
      constructor
      · intro hw
        exact ⟨fun i ↦ hw.1 i.1 i.2.1 i.2.2, fun j ↦ hw.2 j.1 j.2⟩
      · rintro ⟨hw1, hw2⟩
        exact ⟨fun i hi1 hi2 ↦ hw1 ⟨i, hi1, hi2⟩, fun j hj ↦ hw2 ⟨j, hj⟩⟩
    have hconv : Convex ℝ (aviCriticalCone D E b x y lam dx) := by
      rw [hK]
      exact Optimization.convex_upperConstraintSet_of_affine g h hg_aff hh_aff
    have hg_diff : ∀ i, DifferentiableAt ℝ (g i) dy := fun i ↦ by
      have heq : g i = fun w ↦ matrixRowCLM E i.1 w + cIneq i := funext (hg_aff i)
      rw [heq]
      exact ((matrixRowCLM E i.1).hasFDerivAt.add_const (cIneq i)).differentiableAt
    have hh_diff : ∀ j, DifferentiableAt ℝ (h j) dy := fun j ↦ by
      have heq : h j = fun w ↦ matrixRowCLM E j.1 w + cEq j := funext (hh_aff j)
      rw [heq]
      exact ((matrixRowCLM E j.1).hasFDerivAt.add_const (cEq j)).differentiableAt
    have hacq : (⟨fun _ ↦ 0, h, fun i w ↦ -g i w⟩ :
        Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin m)) ιEq ιIneq).HasACQ dy :=
      Optimization.hasACQ_upper_of_affine g h hg_aff hh_aff (hK ▸ hdy)
    have hgrad_g : ∀ i, ∇ (g i) dy = WithLp.toLp 2 (E i.1) := fun i ↦ by
      have heq : g i = fun w ↦ (Matrix.mulVec E w.ofLp) i.1 + cIneq i := funext fun w ↦ by
        simp only [g, cIneq, Pi.add_apply]
        ring
      rw [heq]
      exact gradient_affineRow E i.1 (cIneq i) dy
    have hgrad_h : ∀ j, ∇ (h j) dy = WithLp.toLp 2 (E j.1) := fun j ↦ by
      have heq : h j = fun w ↦ (Matrix.mulVec E w.ofLp) j.1 + cEq j := funext fun w ↦ by
        simp only [h, cEq, Pi.add_apply]
        ring
      rw [heq]
      exact gradient_affineRow E j.1 (cEq j) dy
    have hsum_split : ∀ (dlam : Fin ℓ → ℝ),
        (∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i < 0 → dlam i = 0) →
        (∑ i : ιIneq, dlam i.1 • WithLp.toLp 2 (E i.1)) +
          (∑ j : ιEq, dlam j.1 • WithLp.toLp 2 (E j.1)) =
        ∑ i : Fin ℓ, dlam i • WithLp.toLp 2 (E i) := by
      intro dlam hdlam_zero
      let sIneq : Finset (Fin ℓ) := Finset.univ.filter fun i ↦
        (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i = 0 ∧ lam i = 0
      let sEq : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ 0 < lam i
      have hdisj : Disjoint sIneq sEq := by
        rw [Finset.disjoint_filter]
        intro i _ h1 h2
        linarith [h1.2]
      have h1 : (∑ i : ιIneq, dlam i.1 • WithLp.toLp 2 (E i.1)) =
          ∑ i ∈ sIneq, dlam i • WithLp.toLp 2 (E i) :=
        (Finset.sum_subtype sIneq
          (fun i ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ i)))
          (fun i ↦ dlam i • WithLp.toLp 2 (E i))).symm
      have h2 : (∑ j : ιEq, dlam j.1 • WithLp.toLp 2 (E j.1)) =
          ∑ j ∈ sEq, dlam j • WithLp.toLp 2 (E j) :=
        (Finset.sum_subtype sEq
          (fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
          (fun j ↦ dlam j • WithLp.toLp 2 (E j))).symm
      rw [h1, h2, ← Finset.sum_union hdisj]
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      have hlt : (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i < 0 := by
        by_contra hnot
        have heq0 : (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i = 0 :=
          le_antisymm (hfeas i) (le_of_not_gt hnot)
        rcases lt_or_eq_of_le (hlam_nn i) with hpos | hzero
        · exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩))
        · exact hi (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq0, hzero.symm⟩))
      simp [hdlam_zero i hlt]
    rw [Optimization.isVariationalInequalitySol_iff_exists_kkt_upper_of_eq_of_hasACQ
      g h hK hconv hdy hg_diff hh_diff hacq]
    constructor
    · rintro ⟨μIneq, μEq, hnn, hcomp_dir, hstat⟩
      let dlam : Fin ℓ → ℝ := fun i ↦
        if h1 : (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i = 0 ∧ lam i = 0 then
          μIneq ⟨i, h1⟩
        else if h2 : 0 < lam i then
          μEq ⟨i, h2⟩
        else 0
      have hdlam_neg : ∀ i, (Matrix.mulVec D x.ofLp + Matrix.mulVec E y.ofLp + b) i < 0 →
          dlam i = 0 := by
        intro i hi
        have hlam0 : lam i = 0 := (mul_eq_zero.mp (hcomp i)).resolve_right hi.ne
        dsimp only [dlam]
        split_ifs with h1 h2
        · exact False.elim (hi.ne h1.1)
        · exact False.elim ((lt_irrefl (0 : ℝ)) (hlam0 ▸ h2))
        · rfl
      have hdlam_Ineq : ∀ i : ιIneq, dlam i.1 = μIneq i := fun i ↦ by
        dsimp only [dlam]
        split_ifs with h1
        · rfl
        · exact False.elim (h1 i.2)
        · exact False.elim (h1 i.2)
      have hdlam_Eq : ∀ j : ιEq, dlam j.1 = μEq j := fun j ↦ by
        dsimp only [dlam]
        split_ifs with h1 h2
        · exact False.elim ((ne_of_gt j.2) h1.2)
        · rfl
        · exact False.elim (h2 j.2)
      refine ⟨dlam, ?_, hdlam_neg, fun i hi ↦ hdy.2 i hi, fun i hi1 hi2 ↦ ?_⟩
      · simp only [hgrad_g, hgrad_h] at hstat
        have hsum : (∑ i : ιIneq, μIneq i • WithLp.toLp 2 (E i.1)) +
            (∑ j : ιEq, μEq j • WithLp.toLp 2 (E j.1)) =
            WithLp.toLp 2 (Matrix.mulVec E.transpose dlam) := by
          rw [← sum_smul_row_eq_mulVec_transpose, ← hsum_split dlam hdlam_neg]
          congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by rw [hdlam_Ineq i]
          · exact Finset.sum_congr rfl fun j _ ↦ by rw [hdlam_Eq j]
        rw [add_assoc, hsum, ← WithLp.toLp_add] at hstat
        exact congrArg WithLp.ofLp hstat
      · refine ⟨hdy.1 i hi1 hi2, ?_, ?_⟩
        · rw [hdlam_Ineq ⟨i, hi1, hi2⟩]
          exact hnn ⟨i, hi1, hi2⟩
        · rw [hdlam_Ineq ⟨i, hi1, hi2⟩]
          exact hcomp_dir ⟨i, hi1, hi2⟩
    · rintro ⟨dlam, hstat, hdlam_neg, _, hdlam_deg⟩
      refine ⟨fun i ↦ dlam i.1, fun j ↦ dlam j.1, fun i ↦ (hdlam_deg i.1 i.2.1 i.2.2).2.1,
        fun i ↦ (hdlam_deg i.1 i.2.1 i.2.2).2.2, ?_⟩
      simp only [hgrad_g, hgrad_h]
      rw [add_assoc, hsum_split dlam hdlam_neg, sum_smul_row_eq_mulVec_transpose,
        ← WithLp.toLp_add, hstat]
      rfl
  · constructor
    · intro hsol
      exact False.elim (hdy hsol.1)
    · rintro ⟨_, _, _, hEq_dir, hDeg_dir⟩
      exact False.elim (hdy ⟨fun i hi1 hi2 ↦ (hDeg_dir i hi1 hi2).1, hEq_dir⟩)

end PolyhedralAVIKKTEquiv

/-! ### 3. Piecewise Polyhedrality and Local Tangent-Cone Inclusion -/

section PiecewisePolyhedral

private def aviMpecLiftedPiece {n m ℓ : ℕ}
    (Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (I : Finset (Fin ℓ)) :
    Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × (Fin ℓ → ℝ)) :=
  {p | p.1 ∈ Z ∧
    (∀ i, 0 ≤ p.2 i) ∧
    (∀ i, (Matrix.mulVec D p.1.1.ofLp + Matrix.mulVec E p.1.2.ofLp + b) i ≤ 0) ∧
    Matrix.mulVec P p.1.1.ofLp + Matrix.mulVec Q p.1.2.ofLp + q +
      Matrix.mulVec E.transpose p.2 = 0 ∧
    (∀ i ∈ I, (Matrix.mulVec D p.1.1.ofLp + Matrix.mulVec E p.1.2.ofLp + b) i = 0) ∧
    (∀ i ∉ I, p.2 i = 0)}

private def aviMpecPiece {n m ℓ : ℕ}
    (Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (I : Finset (Fin ℓ)) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  Prod.fst '' aviMpecLiftedPiece Z D E b P Q q I

private noncomputable def liftedConstraintCLM {n m ℓ : ℕ}
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (i : Fin ℓ) :
    StrongDual ℝ ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × (Fin ℓ → ℝ)) :=
  ((matrixRowCLM D i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))) +
    ((matrixRowCLM E i).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _)))

private theorem liftedConstraintCLM_apply {n m ℓ : ℕ}
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (i : Fin ℓ)
    (p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × (Fin ℓ → ℝ)) :
    liftedConstraintCLM D E i p = (Matrix.mulVec D p.1.1.ofLp + Matrix.mulVec E p.1.2.ofLp) i := by
  simp [liftedConstraintCLM, matrixRowCLM_apply]

private noncomputable def liftedStationarityCLM {n m ℓ : ℕ}
    (E : Matrix (Fin ℓ) (Fin m) ℝ) (P : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    StrongDual ℝ ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × (Fin ℓ → ℝ)) :=
  ((matrixRowCLM P j).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))) +
    ((matrixRowCLM Q j).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _))) +
    ∑ i : Fin ℓ, (E i j) • ((ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.snd ℝ _ _))

private theorem liftedStationarityCLM_apply {n m ℓ : ℕ}
    (E : Matrix (Fin ℓ) (Fin m) ℝ) (P : Matrix (Fin m) (Fin n) ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) (j : Fin m)
    (p : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × (Fin ℓ → ℝ)) :
    liftedStationarityCLM E P Q j p =
      (Matrix.mulVec P p.1.1.ofLp + Matrix.mulVec Q p.1.2.ofLp +
        Matrix.mulVec E.transpose p.2) j := by
  simp [liftedStationarityCLM, matrixRowCLM_apply, Matrix.mulVec, dotProduct]

private theorem isPolyhedralSet_aviMpecLiftedPiece {n m ℓ : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hZ : IsPolyhedralSet Z)
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (I : Finset (Fin ℓ)) :
    IsPolyhedralSet (aviMpecLiftedPiece Z D E b P Q q I) := by
  classical
  let W := (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) × (Fin ℓ → ℝ)
  let L2 : Fin ℓ → StrongDual ℝ W := fun i ↦
    -((ContinuousLinearMap.proj (R := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))
  let L3 : Fin ℓ → StrongDual ℝ W := fun i ↦ liftedConstraintCLM D E i
  let L4 : Fin m → StrongDual ℝ W := fun j ↦ liftedStationarityCLM E P Q j
  let L5 : Fin m → StrongDual ℝ W := fun j ↦ -liftedStationarityCLM E P Q j
  let L6 : {i : Fin ℓ // i ∈ I} → StrongDual ℝ W := fun i ↦ -liftedConstraintCLM D E i.1
  let L7 : {i : Fin ℓ // i ∉ I} → StrongDual ℝ W := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) i.1).comp (ContinuousLinearMap.snd ℝ _ _)
  let fstW : W →L[ℝ] (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) (Fin ℓ → ℝ)
  let S1 : Set W := fstW ⁻¹' Z
  let S2 : Set W := {p : W | ∀ i, L2 i p ≤ 0}
  let S3 : Set W := {p : W | ∀ i, L3 i p ≤ -b i}
  let S4 : Set W := {p : W | ∀ j, L4 j p ≤ -q j}
  let S5 : Set W := {p : W | ∀ j, L5 j p ≤ q j}
  let S6 : Set W := {p : W | ∀ i, L6 i p ≤ b i.1}
  let S7 : Set W := {p : W | ∀ i, L7 i p ≤ 0}
  have hS1 : IsPolyhedralSet S1 := hZ.preimage_clm fstW
  have hS2 : IsPolyhedralSet S2 := isPolyhedralSet_of_finite L2 (fun _ ↦ 0)
  have hS3 : IsPolyhedralSet S3 := isPolyhedralSet_of_finite L3 (fun i ↦ -b i)
  have hS4 : IsPolyhedralSet S4 := isPolyhedralSet_of_finite L4 (fun j ↦ -q j)
  have hS5 : IsPolyhedralSet S5 := isPolyhedralSet_of_finite L5 q
  have hS6 : IsPolyhedralSet S6 := isPolyhedralSet_of_finite L6 (fun i ↦ b i.1)
  have hS7 : IsPolyhedralSet S7 := isPolyhedralSet_of_finite L7 (fun _ ↦ 0)
  have hEq : aviMpecLiftedPiece Z D E b P Q q I =
      ((((((S1 ∩ S2) ∩ S3) ∩ S4) ∩ S5) ∩ S6) ∩ S7) := by
    ext p
    have hS1_mem : p ∈ S1 ↔ p.1 ∈ Z := Iff.rfl
    have hS2_mem : p ∈ S2 ↔ ∀ i, -p.2 i ≤ 0 := Iff.rfl
    have hS3_mem : p ∈ S3 ↔
        ∀ i, (Matrix.mulVec D p.1.1.ofLp + Matrix.mulVec E p.1.2.ofLp) i ≤ -b i := by
      change (∀ i, L3 i p ≤ -b i) ↔ _
      exact forall_congr' fun i ↦ by dsimp only [L3]; rw [liftedConstraintCLM_apply]
    have hS4_mem : p ∈ S4 ↔
        ∀ j, (Matrix.mulVec P p.1.1.ofLp + Matrix.mulVec Q p.1.2.ofLp +
          Matrix.mulVec E.transpose p.2) j ≤ -q j := by
      change (∀ j, L4 j p ≤ -q j) ↔ _
      exact forall_congr' fun j ↦ by dsimp only [L4]; rw [liftedStationarityCLM_apply]
    have hS5_mem : p ∈ S5 ↔
        ∀ j, -(Matrix.mulVec P p.1.1.ofLp + Matrix.mulVec Q p.1.2.ofLp +
          Matrix.mulVec E.transpose p.2) j ≤ q j := by
      change (∀ j, L5 j p ≤ q j) ↔ _
      exact forall_congr' fun j ↦ by
        dsimp only [L5]
        rw [neg_apply, liftedStationarityCLM_apply]
    have hS6_mem : p ∈ S6 ↔
        ∀ i ∈ I, -(Matrix.mulVec D p.1.1.ofLp + Matrix.mulVec E p.1.2.ofLp) i ≤ b i := by
      change (∀ i : {i : Fin ℓ // i ∈ I}, L6 i p ≤ b i.1) ↔ _
      rw [Subtype.forall]
      exact forall_congr' fun i ↦ forall_congr' fun _ ↦ by
        dsimp only [L6]
        rw [neg_apply, liftedConstraintCLM_apply]
    have hS7_mem : p ∈ S7 ↔ ∀ i ∉ I, p.2 i ≤ 0 := by
      change (∀ i : {i : Fin ℓ // i ∉ I}, p.2 i.1 ≤ 0) ↔ _
      exact Subtype.forall
    simp only [mem_inter_iff, hS1_mem, hS2_mem, hS3_mem, hS4_mem, hS5_mem, hS6_mem, hS7_mem]
    constructor
    · rintro ⟨hpZ, hnn, hprimal, hstat, hact, hinact⟩
      refine ⟨⟨⟨⟨⟨⟨hpZ, fun i ↦ by linarith [hnn i]⟩,
          fun i ↦ by have h := hprimal i; simp only [Pi.add_apply] at h ⊢; linarith⟩,
        fun j ↦ by
          have h := congrFun hstat j
          simp only [Pi.add_apply, Pi.zero_apply] at h ⊢
          linarith⟩,
        fun j ↦ by
          have h := congrFun hstat j
          simp only [Pi.add_apply, Pi.zero_apply] at h ⊢
          linarith⟩,
        fun i hi ↦ by
          have h := hact i hi
          simp only [Pi.add_apply] at h ⊢
          linarith⟩,
        fun i hi ↦ by linarith [hinact i hi]⟩
    · rintro ⟨⟨⟨⟨⟨⟨hpZ, hnn⟩, hprimal⟩, hstat1⟩, hstat2⟩, hact⟩, hinact⟩
      refine ⟨hpZ, fun i ↦ by linarith [hnn i],
        fun i ↦ by have h := hprimal i; simp only [Pi.add_apply] at h ⊢; linarith,
        ?_,
        fun i hi ↦ by
          have h1 := hprimal i; have h2 := hact i hi
          simp only [Pi.add_apply] at h1 h2 ⊢
          linarith,
        fun i hi ↦ by linarith [hnn i, hinact i hi]⟩
      ext j
      have h1 := hstat1 j; have h2 := hstat2 j
      simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 ⊢
      linarith
  rw [hEq]
  exact (((((hS1.inter hS2).inter hS3).inter hS4).inter hS5).inter hS6).inter hS7

private theorem mem_aviMpecLiftedPiece_iff {n m ℓ : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    {D : Matrix (Fin ℓ) (Fin n) ℝ} {E : Matrix (Fin ℓ) (Fin m) ℝ} {b : Fin ℓ → ℝ}
    {P : Matrix (Fin m) (Fin n) ℝ} {Q : Matrix (Fin m) (Fin m) ℝ} {q : Fin m → ℝ}
    {I : Finset (Fin ℓ)}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)} {lam : Fin ℓ → ℝ} :
    (z, lam) ∈ aviMpecLiftedPiece Z D E b P Q q I ↔
      z ∈ Z ∧
      (∀ i, 0 ≤ lam i) ∧
      (∀ i, (Matrix.mulVec D z.1.ofLp + Matrix.mulVec E z.2.ofLp + b) i ≤ 0) ∧
      Matrix.mulVec P z.1.ofLp + Matrix.mulVec Q z.2.ofLp + q +
        Matrix.mulVec E.transpose lam = 0 ∧
      (∀ i ∈ I, (Matrix.mulVec D z.1.ofLp + Matrix.mulVec E z.2.ofLp + b) i = 0) ∧
      (∀ i ∉ I, lam i = 0) := Iff.rfl

private theorem isPolyhedralSet_aviMpecPiece {n m ℓ : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hZ : IsPolyhedralSet Z)
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (I : Finset (Fin ℓ)) :
    IsPolyhedralSet (aviMpecPiece Z D E b P Q q I) :=
  (isPolyhedralSet_aviMpecLiftedPiece hZ D E b P Q q I).image_fst_pi

private theorem aviMpecFeasibleSet_eq_iUnion_aviMpecPiece {n m ℓ : ℕ}
    (Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ) :
    aviMpecFeasibleSet Z D E b P Q q = ⋃ I : Finset (Fin ℓ), aviMpecPiece Z D E b P Q q I := by
  classical
  ext z
  have hmem_feas : z ∈ aviMpecFeasibleSet Z D E b P Q q ↔
      z ∈ Z ∧ (aviLowerMultiplierSet D E b P Q q z.1 z.2).Nonempty :=
    and_congr_right fun _ ↦ isVariationalInequalitySol_polyhedral_iff_exists_kkt D E b P Q q z.1 z.2
  rw [hmem_feas, mem_iUnion]
  simp only [aviMpecPiece, mem_image]
  constructor
  · rintro ⟨hzZ, lam, hnn, hprimal, hstat, hcomp⟩
    let I : Finset (Fin ℓ) := Finset.univ.filter fun i ↦
      (Matrix.mulVec D z.1.ofLp + Matrix.mulVec E z.2.ofLp + b) i = 0
    refine ⟨I, (z, lam), ⟨hzZ, hnn, hprimal, hstat,
      fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi ↦ ?_⟩, rfl⟩
    have hne : (Matrix.mulVec D z.1.ofLp + Matrix.mulVec E z.2.ofLp + b) i ≠ 0 := by
      simpa [I] using hi
    exact (mul_eq_zero.mp (hcomp i)).resolve_right hne
  · rintro ⟨I, ⟨z', lam⟩, hmem, rfl⟩
    rw [mem_aviMpecLiftedPiece_iff] at hmem
    rcases hmem with ⟨hzZ, hnn, hprimal, hstat, hact, hinact⟩
    refine ⟨hzZ, lam, hnn, hprimal, hstat, fun i ↦ ?_⟩
    by_cases hi : i ∈ I
    · rw [hact i hi, mul_zero]
    · rw [hinact i hi, zero_mul]

/-- **Piecewise polyhedrality of AVI-MPEC feasible sets**: whenever `Z` is polyhedral, the
feasible set `aviMpecFeasibleSet Z D E b P Q q` is a finite union of polyhedral sets indexed by
active constraint subsets `I : Finset (Fin ℓ)`. -/
theorem aviMpecFeasibleSet_eq_iUnion_polyhedral {n m ℓ : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hZ : IsPolyhedralSet Z)
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ) :
    ∃ P_piece : Finset (Fin ℓ) → Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
      (∀ I, IsPolyhedralSet (P_piece I)) ∧
      aviMpecFeasibleSet Z D E b P Q q = ⋃ I : Finset (Fin ℓ), P_piece I :=
  ⟨aviMpecPiece Z D E b P Q q,
    fun I ↦ isPolyhedralSet_aviMpecPiece hZ D E b P Q q I,
    aviMpecFeasibleSet_eq_iUnion_aviMpecPiece Z D E b P Q q⟩

/-- **Local tangent-cone inclusion for polyhedral AVI-MPECs**: near any point `zBar`,
every feasible displacement `z - zBar` lies in `posTangentConeAt ℱ zBar`. -/
theorem exists_nhds_sub_mem_posTangentConeAt_aviMpec {n m ℓ : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hZ : IsPolyhedralSet Z)
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    (zBar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    ∃ W ∈ 𝓝 zBar, ∀ z ∈ aviMpecFeasibleSet Z D E b P Q q ∩ W,
      z - zBar ∈ posTangentConeAt (aviMpecFeasibleSet Z D E b P Q q) zBar := by
  classical
  rcases aviMpecFeasibleSet_eq_iUnion_polyhedral hZ D E b P Q q with ⟨P_piece, hpoly, hUnion⟩
  let W : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
    ⋂ (I : Finset (Fin ℓ)) (_ : zBar ∉ P_piece I), (P_piece I)ᶜ
  have hW_open : IsOpen W :=
    isOpen_iInter_of_finite fun I ↦ isOpen_iInter_of_finite fun _ ↦ (hpoly I).isClosed.isOpen_compl
  have hzBar_W : zBar ∈ W := by
    simp only [W, mem_iInter, mem_compl_iff]
    exact fun _ hnot ↦ hnot
  refine ⟨W, hW_open.mem_nhds hzBar_W, fun z ⟨hzℱ, hzW⟩ ↦ ?_⟩
  rw [hUnion] at hzℱ
  rcases mem_iUnion.mp hzℱ with ⟨I, hzI⟩
  have hzBarI : zBar ∈ P_piece I := by
    by_contra hnot
    have hzc : z ∈ (P_piece I)ᶜ := by
      simp only [W, mem_iInter] at hzW
      exact hzW I hnot
    exact hzc hzI
  have hsubI : z - zBar ∈ posTangentConeAt (P_piece I) zBar :=
    VariationalAnalysis.sub_mem_posTangentConeAt_of_convex (hpoly I).convex hzBarI hzI
  have hmono : P_piece I ⊆ aviMpecFeasibleSet Z D E b P Q q := by
    rw [hUnion]
    exact subset_iUnion P_piece I
  exact tangentConeAt_mono hmono hsubI

end PiecewisePolyhedral

/-! ### 4. Proposition 2.1: Geometric Exactness in the AVI Case -/

section Proposition21

private theorem posTangentConeAt_iUnion_finite {E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [Finite ι]
    (A : ι → Set E) (z : E) :
    posTangentConeAt (⋃ i : ι, A i) z = ⋃ i : ι, posTangentConeAt (A i) z := by
  classical
  have := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι,
      posTangentConeAt (⋃ i ∈ s, A i) z = ⋃ i ∈ s, posTangentConeAt (A i) z := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact VariationalAnalysis.posTangentConeAt_of_notMem_closure (by simp)
    | @insert a s _ ih =>
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
      rw [VariationalAnalysis.posTangentConeAt_union, ih]
  simpa using hfin Finset.univ

/-- **Proposition 2.1 (Geometric exactness in the AVI case)**: for a polyhedral AVI-constrained
MPEC with feasible point `zBar`, the Bouligand tangent cone `posTangentConeAt ℱ zBar` coincides
exactly with the MPEC linearized cone `aviMpecLinearizedCone Z D E b P Q q zBar`. -/
theorem posTangentConeAt_aviMpecFeasibleSet_eq_linearizedCone {n m ℓ : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hZ : IsPolyhedralSet Z)
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    {zBar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hzBar : zBar ∈ aviMpecFeasibleSet Z D E b P Q q) :
    posTangentConeAt (aviMpecFeasibleSet Z D E b P Q q) zBar =
      aviMpecLinearizedCone Z D E b P Q q zBar := by
  ext d
  rcases d with ⟨dx, dy⟩
  constructor
  · intro hd
    rw [aviMpecFeasibleSet_eq_iUnion_aviMpecPiece Z D E b P Q q,
      posTangentConeAt_iUnion_finite] at hd
    rcases mem_iUnion.mp hd with ⟨I, hdI⟩
    have hpolyI : IsPolyhedralSet (aviMpecPiece Z D E b P Q q I) :=
      isPolyhedralSet_aviMpecPiece hZ D E b P Q q I
    have hzBarI : zBar ∈ aviMpecPiece Z D E b P Q q I := by
      by_contra hnot
      have hnot_cl : zBar ∉ closure (aviMpecPiece Z D E b P Q q I) := by
        rwa [hpolyI.isClosed.closure_eq]
      rw [VariationalAnalysis.posTangentConeAt_of_notMem_closure hnot_cl] at hdI
      exact hdI
    rcases (hpolyI.mem_posTangentConeAt_iff_exists_pos hzBarI).mp hdI with ⟨t₀, ht₀_pos, hz₁I⟩
    rcases hzBarI with ⟨⟨zBar', lamBar⟩, hBar, hzBar_eq⟩
    simp only at hzBar_eq
    subst hzBar_eq
    rcases hz₁I with ⟨⟨z₁', lam₁⟩, h₁, hz₁_eq⟩
    simp only at hz₁_eq
    rw [mem_aviMpecLiftedPiece_iff] at hBar h₁
    rcases hBar with ⟨hBarZ, hBar_nn, hBar_primal, hBar_stat, hBar_act, hBar_inact⟩
    rcases h₁ with ⟨h₁Z, h₁_nn, h₁_primal, h₁_stat, h₁_act, h₁_inact⟩
    have hZ_tan : (dx, dy) ∈ posTangentConeAt Z zBar' := by
      rw [hZ.mem_posTangentConeAt_iff_exists_pos hBarZ]
      exact ⟨t₀, ht₀_pos, hz₁_eq ▸ h₁Z⟩
    have hBar_comp : ∀ i,
        lamBar i * (Matrix.mulVec D zBar'.1.ofLp + Matrix.mulVec E zBar'.2.ofLp + b) i = 0 := by
      intro i
      by_cases hi : i ∈ I
      · rw [hBar_act i hi, mul_zero]
      · rw [hBar_inact i hi, zero_mul]
    have hBar_mult : lamBar ∈ aviLowerMultiplierSet D E b P Q q zBar'.1 zBar'.2 :=
      ⟨hBar_nn, hBar_primal, hBar_stat, hBar_comp⟩
    refine ⟨hZ_tan, lamBar, hBar_mult, ?_⟩
    rw [isVariationalInequalitySol_aviCriticalCone_iff_exists_kkt D E b P Q zBar'.1 zBar'.2
      lamBar dx dy hBar_nn hBar_primal hBar_comp]
    have hstep1 : z₁'.1.ofLp = zBar'.1.ofLp + t₀ • dx.ofLp := by
      have h := congrArg Prod.fst hz₁_eq
      exact congrArg WithLp.ofLp h
    have hstep2 : z₁'.2.ofLp = zBar'.2.ofLp + t₀ • dy.ofLp := by
      have h := congrArg Prod.snd hz₁_eq
      exact congrArg WithLp.ofLp h
    have hg_diff : ∀ i,
        (Matrix.mulVec D z₁'.1.ofLp + Matrix.mulVec E z₁'.2.ofLp + b) i =
          (Matrix.mulVec D zBar'.1.ofLp + Matrix.mulVec E zBar'.2.ofLp + b) i +
            t₀ * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i := fun i ↦ by
      rw [hstep1, hstep2, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    let dlam : Fin ℓ → ℝ := t₀⁻¹ • (lam₁ - lamBar)
    refine ⟨dlam, ?_, ?_, ?_, ?_⟩
    · ext j
      have h1j := congrFun h₁_stat j
      have h0j := congrFun hBar_stat j
      rw [hstep1, hstep2, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul] at h1j
      have hEt : (Matrix.mulVec E.transpose dlam) j =
          t₀⁻¹ * ((Matrix.mulVec E.transpose lam₁) j - (Matrix.mulVec E.transpose lamBar) j) := by
        simp only [dlam, Matrix.mulVec_smul, Matrix.mulVec_sub, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h1j h0j ⊢
      rw [hEt]
      have hsub : t₀ * ((Matrix.mulVec P dx.ofLp) j + (Matrix.mulVec Q dy.ofLp) j) +
          ((Matrix.mulVec E.transpose lam₁) j - (Matrix.mulVec E.transpose lamBar) j) = 0 := by
        linarith
      have hmul : t₀⁻¹ * (t₀ * ((Matrix.mulVec P dx.ofLp) j + (Matrix.mulVec Q dy.ofLp) j) +
          ((Matrix.mulVec E.transpose lam₁) j - (Matrix.mulVec E.transpose lamBar) j)) = 0 := by
        rw [hsub, mul_zero]
      have hcancel : t₀⁻¹ * (t₀ * ((Matrix.mulVec P dx.ofLp) j + (Matrix.mulVec Q dy.ofLp) j)) =
          (Matrix.mulVec P dx.ofLp) j + (Matrix.mulVec Q dy.ofLp) j := by
        rw [← mul_assoc, inv_mul_cancel₀ ht₀_pos.ne', one_mul]
      linarith
    · intro i hi_neg
      have hnotI : i ∉ I := fun hiI ↦ by linarith [hBar_act i hiI]
      simp only [dlam, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h₁_inact i hnotI,
        hBar_inact i hnotI, sub_self, mul_zero]
    · intro i hi_pos
      have hiI : i ∈ I := by
        by_contra hnotI
        linarith [hBar_inact i hnotI]
      have hdiff := hg_diff i
      rw [h₁_act i hiI, hBar_act i hiI, zero_add] at hdiff
      exact (mul_eq_zero.mp hdiff.symm).resolve_left ht₀_pos.ne'
    · intro i hi_eq0 hlam0
      have hprimal_dir : (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i ≤ 0 := by
        have hdiff := hg_diff i
        rw [hi_eq0, zero_add] at hdiff
        have hle : t₀ * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i ≤ 0 := by
          linarith [h₁_primal i]
        exact nonpos_of_mul_nonpos_right hle ht₀_pos
      have hdlam_nn : 0 ≤ dlam i := by
        simp only [dlam, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hlam0, sub_zero]
        exact mul_nonneg (inv_nonneg.mpr ht₀_pos.le) (h₁_nn i)
      refine ⟨hprimal_dir, hdlam_nn, ?_⟩
      by_cases hiI : i ∈ I
      · have hdiff := hg_diff i
        rw [h₁_act i hiI, hi_eq0, zero_add] at hdiff
        have hdir0 : (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i = 0 :=
          (mul_eq_zero.mp hdiff.symm).resolve_left ht₀_pos.ne'
        rw [hdir0, mul_zero]
      · have hdlam0 : dlam i = 0 := by
          simp only [dlam, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h₁_inact i hiI, hlam0,
            sub_self, mul_zero]
        rw [hdlam0, zero_mul]
  · rintro ⟨hdZ, lamBar, hBar_mult, hVI⟩
    rcases hBar_mult with ⟨hBar_nn, hBar_primal, hBar_stat, hBar_comp⟩
    rw [isVariationalInequalitySol_aviCriticalCone_iff_exists_kkt D E b P Q zBar.1 zBar.2
      lamBar dx dy hBar_nn hBar_primal hBar_comp] at hVI
    rcases hVI with ⟨dlam, hdlam_stat, hdlam_neg, hEq_dir, hDeg_dir⟩
    rcases (hZ.mem_posTangentConeAt_iff_exists_pos hzBar.1).mp hdZ with ⟨tZ, htZ_pos, htZ_mem⟩
    have hZ_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), zBar + t • (dx, dy) ∈ Z := by
      have hIoo : Set.Ioo (0 : ℝ) tZ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT htZ_pos
      filter_upwards [hIoo] with t ht
      have hconv := hZ.convex hzBar.1 htZ_mem (a := 1 - t / tZ) (b := t / tZ)
        (sub_nonneg.mpr ((div_le_one htZ_pos).mpr ht.2.le))
        (div_nonneg ht.1.le htZ_pos.le) (sub_add_cancel 1 (t / tZ))
      have heq : (1 - t / tZ) • zBar + (t / tZ) • (zBar + tZ • (dx, dy)) =
          zBar + t • (dx, dy) := by
        rw [smul_add, smul_smul, div_mul_cancel₀ _ htZ_pos.ne', ← add_assoc, ← add_smul,
          sub_add_cancel, one_smul]
      rwa [heq] at hconv
    have hlam_nn_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin ℓ, 0 ≤ (lamBar + t • dlam) i :=
      Filter.eventually_all.mpr fun i ↦ by
        rcases lt_or_eq_of_le (hBar_nn i) with hpos | hzero
        · have hcont : Continuous (fun t : ℝ ↦ lamBar i + t * dlam i) :=
            continuous_const.add (continuous_id.mul continuous_const)
          have h0 : 0 < (fun t : ℝ ↦ lamBar i + t * dlam i) 0 := by simpa using hpos
          exact nhdsWithin_le_nhds (((hcont.tendsto 0).eventually (Ioi_mem_nhds h0)).mono
            fun _ h ↦ h.le)
        · have hlam0 : lamBar i = 0 := hzero.symm
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlam0, zero_add]
          rcases lt_or_eq_of_le (hBar_primal i) with hneg | heq0
          · rw [hdlam_neg i hneg, mul_zero]
          · exact mul_nonneg ht.le (hDeg_dir i heq0 hlam0).2.1
    have hprimal_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ i : Fin ℓ,
        (Matrix.mulVec D (zBar.1 + t • dx).ofLp +
          Matrix.mulVec E (zBar.2 + t • dy).ofLp + b) i ≤ 0 :=
      Filter.eventually_all.mpr fun i ↦ by
        have hstep : ∀ t : ℝ,
            (Matrix.mulVec D (zBar.1 + t • dx).ofLp +
              Matrix.mulVec E (zBar.2 + t • dy).ofLp + b) i =
            (Matrix.mulVec D zBar.1.ofLp + Matrix.mulVec E zBar.2.ofLp + b) i +
              t * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i := fun t ↦ by
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        rcases lt_or_eq_of_le (hBar_primal i) with hneg | heq0
        · have hcont : Continuous (fun t : ℝ ↦
              (Matrix.mulVec D zBar.1.ofLp + Matrix.mulVec E zBar.2.ofLp + b) i +
                t * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i) :=
            continuous_const.add (continuous_id.mul continuous_const)
          have h0 : (fun t : ℝ ↦
              (Matrix.mulVec D zBar.1.ofLp + Matrix.mulVec E zBar.2.ofLp + b) i +
                t * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i) 0 < 0 := by
            simpa using hneg
          exact nhdsWithin_le_nhds (((hcont.tendsto 0).eventually (Iio_mem_nhds h0)).mono
            fun t ht ↦ by rw [hstep t]; exact ht.le)
        · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          rw [hstep t, heq0, zero_add]
          rcases lt_or_eq_of_le (hBar_nn i) with hpos | hzero
          · rw [hEq_dir i hpos, mul_zero]
          · exact mul_nonpos_of_nonneg_of_nonpos ht.le (hDeg_dir i heq0 hzero.symm).1
    have hfeas_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        zBar + t • (dx, dy) ∈ aviMpecFeasibleSet Z D E b P Q q := by
      filter_upwards [hZ_ev, hlam_nn_ev, hprimal_ev] with t htZ ht_nn ht_primal
      refine ⟨htZ, ?_⟩
      rw [isVariationalInequalitySol_polyhedral_iff_exists_kkt]
      refine ⟨lamBar + t • dlam, ht_nn, ht_primal, ?_, ?_⟩
      · ext j
        have h0j := congrFun hBar_stat j
        have hdj := congrFun hdlam_stat j
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, WithLp.ofLp_add,
          WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          Pi.zero_apply, smul_eq_mul] at h0j hdj ⊢
        calc (Matrix.mulVec P zBar.1.ofLp j + t * Matrix.mulVec P dx.ofLp j) +
              (Matrix.mulVec Q zBar.2.ofLp j + t * Matrix.mulVec Q dy.ofLp j) + q j +
              (Matrix.mulVec E.transpose lamBar j + t * Matrix.mulVec E.transpose dlam j)
          _ = (Matrix.mulVec P zBar.1.ofLp j + Matrix.mulVec Q zBar.2.ofLp j + q j +
                Matrix.mulVec E.transpose lamBar j) +
              t * (Matrix.mulVec P dx.ofLp j + Matrix.mulVec Q dy.ofLp j +
                Matrix.mulVec E.transpose dlam j) := by ring
          _ = 0 := by rw [h0j, hdj, mul_zero, add_zero]
      · intro i
        have hstep :
            (Matrix.mulVec D (zBar.1 + t • dx).ofLp +
              Matrix.mulVec E (zBar.2 + t • dy).ofLp + b) i =
            (Matrix.mulVec D zBar.1.ofLp + Matrix.mulVec E zBar.2.ofLp + b) i +
              t * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i := by
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        change (lamBar i + t * dlam i) *
            (Matrix.mulVec D (zBar.1 + t • dx).ofLp +
              Matrix.mulVec E (zBar.2 + t • dy).ofLp + b) i = 0
        rw [hstep]
        rcases lt_or_eq_of_le (hBar_primal i) with hneg | heq0
        · have hlam0 : lamBar i = 0 := (mul_eq_zero.mp (hBar_comp i)).resolve_right hneg.ne
          rw [hlam0, hdlam_neg i hneg, mul_zero, add_zero, zero_mul]
        · rcases lt_or_eq_of_le (hBar_nn i) with hpos | hzero
          · rw [heq0, hEq_dir i hpos, mul_zero, add_zero, mul_zero]
          · have hlam0 : lamBar i = 0 := hzero.symm
            rw [heq0, hlam0, zero_add, zero_add]
            have hc := (hDeg_dir i heq0 hlam0).2.2
            calc (t * dlam i) * (t * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i)
              _ = t * t * (dlam i * (Matrix.mulVec D dx.ofLp + Matrix.mulVec E dy.ofLp) i) := by
                  ring
              _ = 0 := by rw [hc, mul_zero]
    refine VariationalAnalysis.mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hfeas_ev ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

end Proposition21

/-! ### 5. Proposition 2.2: Sufficiency under Pseudoconvexity for Polyhedral AVI-MPECs -/

section Proposition22

/-- **Proposition 2.2 (Sufficiency under pseudoconvexity)**: if `Z` is polyhedral and the
objective `f` is pseudoconvex on `ℱ := aviMpecFeasibleSet Z D E b P Q q`, then every stationary
point `zBar ∈ ℱ` (satisfying `0 ≤ fderiv ℝ f zBar d` for all `d ∈ posTangentConeAt ℱ zBar`) is a
local minimizer of `f` on `ℱ`. -/
theorem isLocalMinOn_of_stationary_of_pseudoconvexOn_aviMpec {n m ℓ : ℕ}
    {Z : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))}
    (hZ : IsPolyhedralSet Z)
    (D : Matrix (Fin ℓ) (Fin n) ℝ) (E : Matrix (Fin ℓ) (Fin m) ℝ) (b : Fin ℓ → ℝ)
    (P : Matrix (Fin m) (Fin n) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (q : Fin m → ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) → ℝ}
    {zBar : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)}
    (hzBar : zBar ∈ aviMpecFeasibleSet Z D E b P Q q)
    (hpseudo : IsPseudoconvexOn f (aviMpecFeasibleSet Z D E b P Q q))
    (hstat : ∀ d ∈ posTangentConeAt (aviMpecFeasibleSet Z D E b P Q q) zBar,
      0 ≤ fderiv ℝ f zBar d) :
    IsLocalMinOn f (aviMpecFeasibleSet Z D E b P Q q) zBar := by
  rcases exists_nhds_sub_mem_posTangentConeAt_aviMpec hZ D E b P Q q zBar with ⟨W, hW, hsub⟩
  rw [IsLocalMinOn, IsMinFilter, Filter.Eventually, mem_nhdsWithin]
  rcases mem_nhds_iff.mp hW with ⟨U, hUW, hUopen, hzU⟩
  refine ⟨U, hUopen, hzU, fun z ⟨hzU', hzℱ⟩ ↦ ?_⟩
  exact hpseudo zBar hzBar z hzℱ (hstat (z - zBar) (hsub z ⟨hzℱ, hUW hzU'⟩))

end Proposition22

/-! ### 6. Concrete Non-Vacuity Witness for Propositions 2.1 and 2.2 -/

section ConcreteWitness

/-- Non-degenerate 1D×1D witness (`Z = Set.univ`, `y ≥ 0`, `F(x, y) = x + y - 1`,
`f(x, y) = (1/2)(x - 1)² + (1/2)(y - 2)²`, `zBar = (0, 1)`) satisfying all hypotheses and
conclusions of Propositions 2.1 and 2.2. -/
theorem exists_witness_polyhedral_aviMpec_props :
    ∃ (Z : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (D E : Matrix (Fin 1) (Fin 1) ℝ) (b : Fin 1 → ℝ)
      (P Q : Matrix (Fin 1) (Fin 1) ℝ) (q : Fin 1 → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ)
      (zBar : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
      IsPolyhedralSet Z ∧
      zBar ∈ aviMpecFeasibleSet Z D E b P Q q ∧
      IsPseudoconvexOn f (aviMpecFeasibleSet Z D E b P Q q) ∧
      (∀ d ∈ posTangentConeAt (aviMpecFeasibleSet Z D E b P Q q) zBar,
        0 ≤ fderiv ℝ f zBar d) ∧
      posTangentConeAt (aviMpecFeasibleSet Z D E b P Q q) zBar =
        aviMpecLinearizedCone Z D E b P Q q zBar ∧
      IsLocalMinOn f (aviMpecFeasibleSet Z D E b P Q q) zBar := by
  let Z : Set (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := Set.univ
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let E : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (-1 : ℝ)
  let b : Fin 1 → ℝ := 0
  let P : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let Q : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let q : Fin 1 → ℝ := fun _ ↦ -1
  let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * (z.1.ofLp 0 - 1) ^ 2 + (1 / 2 : ℝ) * (z.2.ofLp 0 - 2) ^ 2
  let zBar : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    (WithLp.toLp 2 (fun _ ↦ (0 : ℝ)), WithLp.toLp 2 (fun _ ↦ (1 : ℝ)))
  have hZ : IsPolyhedralSet Z := ⟨0, Fin.elim0, Fin.elim0, by ext z; simp [Z]⟩
  have hzBar : zBar ∈ aviMpecFeasibleSet Z D E b P Q q := by
    refine ⟨trivial, ?_⟩
    rw [isVariationalInequalitySol_polyhedral_iff_exists_kkt]
    refine ⟨0, fun _ ↦ le_rfl, fun i ↦ ?_, ?_, fun i ↦ by simp⟩
    · fin_cases i
      simp [D, E, b, zBar, Matrix.mulVec, dotProduct]
    · ext i
      fin_cases i
      simp [E, P, Q, q, zBar, Matrix.mulVec, dotProduct]
  have hquad_fderiv :
      ∀ (L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) (c : ℝ)
        (z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
        HasFDerivAt (fun w ↦ (1 / 2 : ℝ) * (L w - c) ^ 2) ((L z - c) • L) z := by
    intro L c z
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont : Continuous (fun h : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 / 2 : ℝ) * ‖L‖ ^ 2 * ‖h‖) :=
      continuous_const.mul continuous_norm
    have h0 : (1 / 2 : ℝ) * ‖L‖ ^ 2 * ‖(0 : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))‖ <
        ε := by
      simpa using hε
    filter_upwards [(hcont.tendsto 0).eventually (Iio_mem_nhds h0)] with h hh
    have halg : (1 / 2 : ℝ) * (L (z + h) - c) ^ 2 - (1 / 2 : ℝ) * (L z - c) ^ 2 -
        ((L z - c) • L) h = (1 / 2 : ℝ) * (L h) ^ 2 := by
      simp only [map_add, smul_apply, smul_eq_mul]
      ring
    rw [halg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
      abs_sq]
    have hLh : |L h| ≤ ‖L‖ * ‖h‖ := L.le_opNorm h
    have hsq : (L h) ^ 2 ≤ (‖L‖ * ‖h‖) ^ 2 := by
      rw [← sq_abs (L h)]
      exact pow_le_pow_left₀ (abs_nonneg _) hLh 2
    calc (1 / 2 : ℝ) * (L h) ^ 2
      _ ≤ (1 / 2 : ℝ) * (‖L‖ * ‖h‖) ^ 2 := by linarith
      _ = ((1 / 2 : ℝ) * ‖L‖ ^ 2 * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  have hf_fderiv : ∀ z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
      ∀ d : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1),
        fderiv ℝ f z d = (z.1.ofLp 0 - 1) * d.1.ofLp 0 + (z.2.ofLp 0 - 2) * d.2.ofLp 0 := by
    intro z d
    let eval1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.fst ℝ _ _)
    let eval2 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).comp (ContinuousLinearMap.snd ℝ _ _)
    have hsum : HasFDerivAt f ((eval1 z - 1) • eval1 + (eval2 z - 2) • eval2) z :=
      (hquad_fderiv eval1 1 z).add (hquad_fderiv eval2 2 z)
    rw [hsum.fderiv]
    simp [eval1, eval2]
  have hpseudo : IsPseudoconvexOn f (aviMpecFeasibleSet Z D E b P Q q) := by
    intro z₁ _ z₂ _ hge
    rw [hf_fderiv] at hge
    simp only [Prod.fst_sub, Prod.snd_sub, WithLp.ofLp_sub, Pi.sub_apply] at hge
    have hsq1 : 0 ≤ (z₂.1.ofLp 0 - z₁.1.ofLp 0) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (z₂.2.ofLp 0 - z₁.2.ofLp 0) ^ 2 := sq_nonneg _
    simp only [f]
    nlinarith [hsq1, hsq2]
  have htan_eq : posTangentConeAt (aviMpecFeasibleSet Z D E b P Q q) zBar =
      aviMpecLinearizedCone Z D E b P Q q zBar :=
    posTangentConeAt_aviMpecFeasibleSet_eq_linearizedCone hZ D E b P Q q hzBar
  have hstat : ∀ d ∈ posTangentConeAt (aviMpecFeasibleSet Z D E b P Q q) zBar,
      0 ≤ fderiv ℝ f zBar d := by
    intro d hd
    rw [htan_eq] at hd
    rcases hd with ⟨_, lam, hlam, hVI⟩
    rw [isVariationalInequalitySol_aviCriticalCone_iff_exists_kkt D E b P Q zBar.1 zBar.2 lam
      d.1 d.2 hlam.1 hlam.2.1 hlam.2.2.2] at hVI
    rcases hVI with ⟨dlam, hdlam_stat, hdlam_neg, _, _⟩
    have hdlam0 : dlam 0 = 0 := by
      apply hdlam_neg 0
      simp [D, E, b, zBar, Matrix.mulVec, dotProduct]
    have hsum0 : d.1.ofLp 0 + d.2.ofLp 0 = 0 := by
      have h0 := congrFun hdlam_stat 0
      simp only [E, P, Q, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.transpose_apply, Pi.add_apply, Pi.zero_apply, hdlam0, mul_zero, add_zero,
        one_mul] at h0
      exact h0
    rw [hf_fderiv]
    simp only [zBar]
    linarith
  have hmin : IsLocalMinOn f (aviMpecFeasibleSet Z D E b P Q q) zBar :=
    isLocalMinOn_of_stationary_of_pseudoconvexOn_aviMpec hZ D E b P Q q hzBar hpseudo hstat
  exact ⟨Z, D, E, b, P, Q, q, f, zBar, hZ, hzBar, hpseudo, hstat, htan_eq, hmin⟩

end ConcreteWitness

end Papers.arxiv_2604_20988
