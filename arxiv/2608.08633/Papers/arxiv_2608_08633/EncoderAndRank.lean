module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Polemitis, Nicholas Christakis,
   Dimitris Drikakis, "Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in
   Coarse Upwind Finite-Volume Prediction", arXiv:2608.08633, https://arxiv.org/abs/2608.08633.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08633.Defs
import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Tactic

/-!
# Excess Memory Dimension, Continuous Encoder Bounds, and Exact Observation Rank

Formalization of Section 4 (`\label{sec:exact_fh}`, lines 566–991) of Polemitis, Christakis,
and Drikakis (`arXiv:2608.08633`), under standard Lean axioms inside
`namespace Papers.arxiv_2608_08633`.

## Main declarations

- `excessMemoryDim`: centralized finite-horizon excess memory dimension
  $d_L^{\mathrm{cen}}(\Omega)$.
- `continuousEncoder_rank_le`, `continuousEncoder_rank_le_on_image`,
  `continuousEncoder_rank_le_of_factor`, `continuousEncoder_matrixRank_le`:
  continuous encoder rank lower bound.
- `parentSlice`, `anchoredQueue`, `rightCollar`, `rawLocalQueue`,
  `outflow_eq_collarToQueueMatrix`, `outflow_eq_rawLocalQueue`, `det_collarToQueueMatrix`,
  `saturated_parentAvg_recurrence`: parent slice restriction, anchored divergence queue,
  collar-to-queue map, and saturated parent-average recurrence.
- `obsMatrix_rank`, `finrank_range_obsMap`: exact observation rank $P + (P - 1)\min\{L, r - 1\}$.
- `centralized_encoder_lower_bound`, `excessMemoryDim_eq`, `productLocal_encoder_lower_bound`,
  `anchoredQueue_attains`, `rawLocalQueue_attains`: centralized and product-local lower bounds and
  exact attainment by the anchored flux-divergence queue and raw local outflow queues.

## Source correspondence

- `sn-article.tex`, lines 566–991.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08633

open scoped Matrix RealInnerProductSpace

section ExcessMemoryAndEncoder

/-- Centralized finite-horizon exact excess memory dimension
$d_L^{\mathrm{cen}}(\Omega)$, the infimum over $d \in \mathbb{N}$ such that there exist a
continuous encoder $M : \Omega \to \mathbb{R}^d$ and a decoder $G$ reconstructing
$\mathcal{O}_L x = G(R x, M(x))$ for all $x \in \Omega$. -/
noncomputable def excessMemoryDim (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (P * r)))) : ℕ :=
  sInf {d : ℕ | ∃ (M : EuclideanSpace ℝ (Fin (P * r)) → EuclideanSpace ℝ (Fin d))
    (G : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin ((L + 1) * P))),
    ContinuousOn M Ω ∧ ∀ x ∈ Ω, obsMap P r L lam x = G (parentAvg P r x, M x)}

/-- Definitional unfolding of `excessMemoryDim`. -/
theorem excessMemoryDim_def (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin (P * r)))) :
    excessMemoryDim P r L lam Ω =
      sInf {d : ℕ | ∃ (M : EuclideanSpace ℝ (Fin (P * r)) → EuclideanSpace ℝ (Fin d))
        (G : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin ((L + 1) * P))),
        ContinuousOn M Ω ∧ ∀ x ∈ Ω, obsMap P r L lam x = G (parentAvg P r x, M x)} := by rfl

/-- **Continuous encoder lower bound** (factorization form):
if $H x$ factors through $(C x, M x)$ on a domain $\Omega$ containing a nonempty open set, with
$M$ continuous on $\Omega$, then $\mathrm{rank}(H) \le \mathrm{rank}(C) + d$. -/
theorem continuousEncoder_rank_le_of_factor {n m p d : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty)
    (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) (hM : ContinuousOn M Ω)
    (hfac : ∀ x ∈ Ω, ∀ y ∈ Ω, C x = C y → M x = M y → H x = H y) :
    Module.finrank ℝ (LinearMap.range H) ≤ Module.finrank ℝ (LinearMap.range C) + d := by
  by_contra hlt
  have hnk : Module.finrank ℝ (LinearMap.range C) + d <
      Module.finrank ℝ (LinearMap.range H) := by omega
  obtain ⟨U, hU_sub, hU_open, ⟨x₀, hx₀⟩⟩ := hΩ
  let V := (LinearMap.ker H)ᗮ
  let k := Module.finrank ℝ (LinearMap.range H)
  let c := Module.finrank ℝ (LinearMap.range C)
  have hk_V : Module.finrank ℝ V = k := by
    have h1 := H.finrank_range_add_finrank_ker
    have h2 := (LinearMap.ker H).finrank_add_finrank_orthogonal
    change k + Module.finrank ℝ (LinearMap.ker H) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at h1
    change Module.finrank ℝ (LinearMap.ker H) + Module.finrank ℝ V =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) at h2
    omega
  let eV := stdOrthonormalBasis ℝ V
  let castV : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z.ofLp (Fin.cast hk_V i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  let ιV : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    V.subtype ∘ₗ eV.repr.symm.toLinearMap ∘ₗ castV
  have hιV_inj : Function.Injective ιV := by
    intro z₁ z₂ heq
    have h1 : castV z₁ = castV z₂ :=
      eV.repr.symm.injective (V.injective_subtype heq)
    ext j
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) ↦
      w.ofLp (Fin.cast hk_V.symm j)) h1
    simpa [castV] using h2
  have hιV_cont : Continuous ιV := LinearMap.continuous_of_finiteDimensional ιV
  let φ : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) := fun z ↦ x₀ + ιV z
  have hφ_cont : Continuous φ := continuous_const.add hιV_cont
  let W : Set (EuclideanSpace ℝ (Fin k)) := φ ⁻¹' U
  have hW_open : IsOpen W := hU_open.preimage hφ_cont
  have h0_W : (0 : EuclideanSpace ℝ (Fin k)) ∈ W := by
    change x₀ + ιV 0 ∈ U
    simpa [map_zero, add_zero] using hx₀
  have hW_ne : W.Nonempty := ⟨0, h0_W⟩
  let eC := stdOrthonormalBasis ℝ (LinearMap.range C)
  let Ccoord : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin c) :=
    eC.repr.toLinearMap ∘ₗ C.rangeRestrict
  have hCcoord_cont : Continuous Ccoord := LinearMap.continuous_of_finiteDimensional Ccoord
  let f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin (c + d)) := fun z ↦
    WithLp.toLp 2 (Fin.append (Ccoord (φ z)).ofLp (M (φ z)).ofLp)
  have hf_cont : ContinuousOn f W := by
    refine (EuclideanSpace.equiv (Fin (c + d)) ℝ).symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i ↦ ?_
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · have heq : (fun z ↦ (Fin.append (Ccoord (φ z)).ofLp (M (φ z)).ofLp) (Fin.castAdd d j)) =
          fun z ↦ (Ccoord (φ z)).ofLp j := by
        ext z; exact Fin.append_left _ _ j
      rw [heq]
      exact ((EuclideanSpace.proj j).continuous.comp (hCcoord_cont.comp hφ_cont)).continuousOn
    · have heq : (fun z ↦ (Fin.append (Ccoord (φ z)).ofLp (M (φ z)).ofLp) (Fin.natAdd c j)) =
          fun z ↦ (M (φ z)).ofLp j := by
        ext z; exact Fin.append_right _ _ j
      rw [heq]
      exact (EuclideanSpace.proj j).continuous.comp_continuousOn
        (hM.comp hφ_cont.continuousOn fun z hz ↦ hU_sub hz)
  have hf_inj : Set.InjOn f W := by
    intro z₁ hz₁ z₂ hz₂ heq
    have happ : Fin.append (Ccoord (φ z₁)).ofLp (M (φ z₁)).ofLp =
        Fin.append (Ccoord (φ z₂)).ofLp (M (φ z₂)).ofLp :=
      congrArg WithLp.ofLp heq
    have hC_eq : C (φ z₁) = C (φ z₂) := by
      have hCc : Ccoord (φ z₁) = Ccoord (φ z₂) := by
        ext j
        have hj := congrFun happ (Fin.castAdd d j)
        simpa [Fin.append_left] using hj
      have hrr : C.rangeRestrict (φ z₁) = C.rangeRestrict (φ z₂) :=
        eC.repr.injective hCc
      exact congrArg Subtype.val hrr
    have hM_eq : M (φ z₁) = M (φ z₂) := by
      ext j
      have hj := congrFun happ (Fin.natAdd c j)
      simpa [Fin.append_right] using hj
    have hH_eq : H (φ z₁) = H (φ z₂) :=
      hfac (φ z₁) (hU_sub hz₁) (φ z₂) (hU_sub hz₂) hC_eq hM_eq
    have hker : ιV z₁ - ιV z₂ ∈ LinearMap.ker H := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      have hsub : H (x₀ + ιV z₁) - H x₀ = H (x₀ + ιV z₂) - H x₀ := by
        simpa [φ] using congrArg (· - H x₀) hH_eq
      simpa [map_add] using hsub
    have horth : ιV z₁ - ιV z₂ ∈ V :=
      V.sub_mem (eV.repr.symm (castV z₁)).2 (eV.repr.symm (castV z₂)).2
    have hbot : ιV z₁ - ιV z₂ ∈ LinearMap.ker H ⊓ (LinearMap.ker H)ᗮ := ⟨hker, horth⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hbot
    exact hιV_inj hbot
  exact ChartedSpace.not_injOn_of_continuousOn_of_lt hnk hW_open hW_ne hf_cont hf_inj

/-- **Continuous encoder lower bound** (attained-image decoder form):
for a decoder $G$ defined on the attained image $\{(C x, M x) : x \in \Omega\}$,
$\mathrm{rank}(H) \le \mathrm{rank}(C) + d$. -/
theorem continuousEncoder_rank_le_on_image {n m p d : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty)
    (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) (hM : ContinuousOn M Ω)
    (G : {q : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) //
        ∃ x ∈ Ω, q = (C x, M x)} → EuclideanSpace ℝ (Fin m))
    (hG : ∀ (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ Ω),
      H x = G ⟨(C x, M x), x, hx, rfl⟩) :
    Module.finrank ℝ (LinearMap.range H) ≤ Module.finrank ℝ (LinearMap.range C) + d := by
  refine continuousEncoder_rank_le_of_factor H C hΩ M hM fun x hx y hy hC hM_eq ↦ ?_
  rw [hG x hx, hG y hy]
  congr 1
  exact Subtype.ext (Prod.ext hC hM_eq)

/-- **Continuous encoder lower bound**:
if $H x = G(C x, M x)$ on $\Omega$ containing a nonempty open set with $M$ continuous on $\Omega$,
then $\mathrm{rank}(H) \le \mathrm{rank}(C) + d$. -/
theorem continuousEncoder_rank_le {n m p d : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))
    (C : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty)
    (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) (hM : ContinuousOn M Ω)
    (G : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hG : ∀ x ∈ Ω, H x = G (C x, M x)) :
    Module.finrank ℝ (LinearMap.range H) ≤ Module.finrank ℝ (LinearMap.range C) + d :=
  continuousEncoder_rank_le_of_factor H C hΩ M hM fun x hx y hy hC hM_eq ↦ by
    rw [hG x hx, hG y hy, hC, hM_eq]

/-- Matrix-rank form of `continuousEncoder_rank_le`. -/
theorem continuousEncoder_matrixRank_le {n m p d : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : ∃ U ⊆ Ω, IsOpen U ∧ U.Nonempty)
    (M : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) (hM : ContinuousOn M Ω)
    (G : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m))
    (hG : ∀ x ∈ Ω, A.toEuclideanLin x = G (B.toEuclideanLin x, M x)) :
    A.rank ≤ B.rank + d := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_eq_finrank_range_toEuclideanLin]
  exact continuousEncoder_rank_le A.toEuclideanLin B.toEuclideanLin hΩ M hM G hG

end ExcessMemoryAndEncoder

section HelperMapsAndRecurrence

/-- Parent slice extraction map `parentSlice P r K : ℝ^{Pr} →ₗ[ℝ] ℝ^r` returning the $r$ fine
cell values `(K, j)` for parent cell `K`. -/
noncomputable def parentSlice (P r : ℕ) (K : Fin P) :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun x := WithLp.toLp 2 fun j : Fin r ↦ x.ofLp (finProdFinEquiv (K, j))
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

/-- Definitional unfolding of `parentSlice`. -/
theorem parentSlice_def (P r : ℕ) (K : Fin P) :
    parentSlice P r K =
      { toFun := fun x ↦ WithLp.toLp 2 fun j : Fin r ↦ x.ofLp (finProdFinEquiv (K, j))
        map_add' := fun _ _ ↦ by ext j; simp
        map_smul' := fun _ _ ↦ by ext j; simp } := by rfl

/-- Coordinatewise action of `parentSlice`. -/
@[simp, grind =]
theorem parentSlice_apply (P r : ℕ) (K : Fin P)
    (x : EuclideanSpace ℝ (Fin (P * r))) (j : Fin r) :
    (parentSlice P r K x).ofLp j = x.ofLp (finProdFinEquiv (K, j)) := by rfl

/-- Anchored flux-divergence queue `(J B \Phi_0, ..., J B \Phi_{q-1})` packing
`(anchorDrop P (periodicDiff P (outflowFlux P r lam t.1 x))).ofLp K` at index
`finProdFinEquiv (t, K)`. -/
noncomputable def anchoredQueue (P r q : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (q * (P - 1))) where
  toFun x := WithLp.toLp 2 fun idx : Fin (q * (P - 1)) ↦
    let p := finProdFinEquiv.symm idx
    (anchorDrop P (periodicDiff P (outflowFlux P r lam p.1.1 x))).ofLp p.2
  map_add' _ _ := by ext idx; simp
  map_smul' _ _ := by ext idx; simp

/-- Definitional unfolding of `anchoredQueue`. -/
theorem anchoredQueue_def (P r q : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    anchoredQueue P r q lam =
      { toFun := fun x ↦ WithLp.toLp 2 fun idx : Fin (q * (P - 1)) ↦
          let p := finProdFinEquiv.symm idx
          (anchorDrop P (periodicDiff P (outflowFlux P r lam p.1.1 x))).ofLp p.2
        map_add' := fun _ _ ↦ by ext idx; simp
        map_smul' := fun _ _ ↦ by ext idx; simp } := by rfl

/-- Block `(t, K)` coordinate of `anchoredQueue`. -/
@[simp, grind =]
theorem anchoredQueue_apply (P r q : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (P * r))) (t : Fin q) (K : Fin (P - 1)) :
    (anchoredQueue P r q lam x).ofLp (finProdFinEquiv (t, K)) =
      (anchorDrop P (periodicDiff P (outflowFlux P r lam t.1 x))).ofLp K := by
  change (anchorDrop P (periodicDiff P
    (outflowFlux P r lam (finProdFinEquiv.symm (finProdFinEquiv (t, K))).1.1 x))).ofLp
      (finProdFinEquiv.symm (finProdFinEquiv (t, K))).2 = _
  rw [Equiv.symm_apply_apply]

/-- Right-collar extraction `rightCollar r q : ℝ^r →ₗ[ℝ] ℝ^q` taking `u` to
`j ↦ u_{r - 1 - j}`. -/
noncomputable def rightCollar (r q : ℕ) [NeZero r] :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) where
  toFun u := WithLp.toLp 2 fun j : Fin q ↦
    u.ofLp ⟨r - 1 - j.1, by have hr := NeZero.pos r; omega⟩
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp

/-- Definitional unfolding of `rightCollar`. -/
theorem rightCollar_def (r q : ℕ) [NeZero r] :
    rightCollar r q =
      { toFun := fun u ↦ WithLp.toLp 2 fun j : Fin q ↦
          u.ofLp ⟨r - 1 - j.1, by have hr := NeZero.pos r; omega⟩
        map_add' := fun _ _ ↦ by ext j; simp
        map_smul' := fun _ _ ↦ by ext j; simp } := by rfl

/-- Coordinatewise action of `rightCollar`. -/
@[simp, grind =]
theorem rightCollar_apply (r q : ℕ) [NeZero r] (u : EuclideanSpace ℝ (Fin r)) (j : Fin q) :
    (rightCollar r q u).ofLp j =
      u.ofLp ⟨r - 1 - j.1, by have hr := NeZero.pos r; omega⟩ := by rfl

/-- Raw parent-local outflow queue `T_q c_K` mapping a parent slice `u ∈ ℝ^r` via
`collarToQueueMatrix q lam` applied to its right collar. -/
noncomputable def rawLocalQueue (r q : ℕ) [NeZero r] (lam : ℝ) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin q) :=
  Matrix.toEuclideanLin (collarToQueueMatrix q lam) ∘ₗ rightCollar r q

/-- Definitional unfolding of `rawLocalQueue`. -/
theorem rawLocalQueue_def (r q : ℕ) [NeZero r] (lam : ℝ) :
    rawLocalQueue r q lam =
      Matrix.toEuclideanLin (collarToQueueMatrix q lam) ∘ₗ rightCollar r q := by rfl

/-- Coordinatewise action of `rawLocalQueue`. -/
@[simp, grind =]
theorem rawLocalQueue_apply (r q : ℕ) [NeZero r] (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin r)) (t : Fin q) :
    (rawLocalQueue r q lam u).ofLp t =
      ∑ j : Fin q, collarToQueueMatrix q lam t j *
        u.ofLp ⟨r - 1 - j.1, by have hr := NeZero.pos r; omega⟩ := by
  rw [rawLocalQueue_def, LinearMap.comp_apply]
  change (collarToQueueMatrix q lam *ᵥ (rightCollar r q u).ofLp) t = _
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [rightCollar_apply]

private lemma fineShift_pow_finProdFinEquiv_of_le (P r : ℕ) [NeZero P] [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) (a : Fin r) (m : ℕ) (hma : m ≤ a.1) :
    ((fineShift (P * r) ^ m) x).ofLp (finProdFinEquiv (K, a)) =
      x.ofLp (finProdFinEquiv (K, ⟨a.1 - m, by omega⟩)) := by
  induction m generalizing x with
  | zero =>
    have ha : (⟨a.1 - 0, by omega⟩ : Fin r) = a := Fin.ext (Nat.sub_zero a.1)
    rw [pow_zero, one_apply_eq_self, ha]
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih (fineShift (P * r) x) (by omega),
      fineShift_finProdFinEquiv]
    have hpos : 0 < a.1 - m := by omega
    simp only [hpos, ↓reduceIte]
    have hsub : (⟨a.1 - m - 1, by omega⟩ : Fin r) = ⟨a.1 - (m + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hsub]

private lemma upwindOp_eq_smul_add (N : ℕ) [NeZero N] (lam : ℝ) :
    upwindOp N lam = lam • fineShift N + (1 - lam) • (1 : Module.End ℝ _) := by
  ext x i
  rw [upwindOp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    one_apply_eq_self, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
    smul_eq_mul, fineShift_apply]
  ring

private lemma upwindOp_pow_eq_sum (N : ℕ) [NeZero N] (lam : ℝ) (t : ℕ) :
    upwindOp N lam ^ t =
      ∑ j ∈ Finset.range (t + 1),
        ((Nat.choose t j : ℝ) * (1 - lam) ^ (t - j) * lam ^ j) • (fineShift N ^ j) := by
  rw [upwindOp_eq_smul_add]
  have hcomm : Commute (lam • fineShift N) ((1 - lam) • (1 : Module.End ℝ _)) :=
    ((Commute.one_right (fineShift N)).smul_left lam).smul_right (1 - lam)
  rw [hcomm.add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_pow, smul_pow, one_pow, mul_smul_comm, mul_one, smul_smul, smul_mul_assoc,
    (Nat.cast_commute (t.choose j) _).symm.eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul]
  congr 1
  ring

/-- Before wraparound (`q ≤ r`), the outgoing flux queue `(outflowFlux P r lam t.1 x).ofLp K`
equals the lower-triangular matrix `collarToQueueMatrix q lam` applied to the right-collar
values `x_{K, r - 1 - j}`. -/
theorem outflow_eq_collarToQueueMatrix (P r q : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hqr : q ≤ r) (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) (t : Fin q) :
    (outflowFlux P r lam t.1 x).ofLp K =
      ∑ j : Fin q, collarToQueueMatrix q lam t j *
        x.ofLp (finProdFinEquiv (K, ⟨r - 1 - j.1, by have := NeZero.pos r; omega⟩)) := by
  have hr : 0 < r := NeZero.pos r
  have hrm : r - 1 < r := Nat.sub_lt hr Nat.one_pos
  rw [outflowFlux_apply, upwindOp_pow_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.range (t.1 + 1),
      lam * (((Nat.choose t.1 j : ℝ) * (1 - lam) ^ (t.1 - j) * lam ^ j) *
        ((fineShift (P * r) ^ j) x).ofLp (finProdFinEquiv (K, ⟨r - 1, hrm⟩))) =
        (Nat.choose t.1 j : ℝ) * (1 - lam) ^ (t.1 - j) * lam ^ (j + 1) *
          x.ofLp (finProdFinEquiv (K, ⟨r - 1 - j, by omega⟩)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjr : j ≤ (⟨r - 1, hrm⟩ : Fin r).1 := by dsimp; omega
    rw [fineShift_pow_finProdFinEquiv_of_le P r x K ⟨r - 1, hrm⟩ j hjr]
    simp only [pow_succ]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hcol : ∀ j : Fin q,
      collarToQueueMatrix q lam t j *
        x.ofLp (finProdFinEquiv (K, ⟨r - 1 - j.1, by omega⟩)) =
        if (j : ℕ) ≤ (t : ℕ) then
          (Nat.choose t.1 j.1 : ℝ) * (1 - lam) ^ (t.1 - j.1) * lam ^ (j.1 + 1) *
            x.ofLp (finProdFinEquiv (K, ⟨r - 1 - j.1, by omega⟩))
        else 0 := by
    intro j
    by_cases hjt : (j : ℕ) ≤ (t : ℕ)
    · rw [collarToQueueMatrix_apply_le lam hjt, ite_eq_left_iff.mpr (fun h ↦ absurd hjt h)]
    · rw [collarToQueueMatrix_apply_gt lam (lt_of_not_ge hjt), zero_mul,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjt)]
  simp_rw [hcol]
  have hsub : Finset.range (t.1 + 1) ⊆ Finset.range q := by
    intro j hj
    rw [Finset.mem_range] at hj ⊢
    omega
  rw [← Finset.sum_range (f := fun j ↦
    if j ≤ t.1 then
      (Nat.choose t.1 j : ℝ) * (1 - lam) ^ (t.1 - j) * lam ^ (j + 1) *
        x.ofLp (finProdFinEquiv (K, ⟨r - 1 - j, by omega⟩))
    else 0)]
  rw [← Finset.sum_subset hsub (fun j _ hj ↦ by
    rw [Finset.mem_range] at hj
    simp [show ¬ j ≤ t.1 by omega])]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  simp [Nat.lt_succ_iff.mp hj]

/-- Before wraparound (`q ≤ r`), `outflowFlux` at `(t, K)` equals `rawLocalQueue` applied to
`parentSlice P r K x`. -/
theorem outflow_eq_rawLocalQueue (P r q : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hqr : q ≤ r) (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) (t : Fin q) :
    (outflowFlux P r lam t.1 x).ofLp K =
      (rawLocalQueue r q lam (parentSlice P r K x)).ofLp t := by
  rw [outflow_eq_collarToQueueMatrix P r q lam hqr x K t, rawLocalQueue_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [parentSlice_apply]

/-- `collarToQueueMatrix q lam` is lower triangular. -/
theorem isLowerTriangular_collarToQueueMatrix (q : ℕ) (lam : ℝ) :
    (collarToQueueMatrix q lam).IsLowerTriangular := fun _ _ hij ↦
  collarToQueueMatrix_apply_gt lam hij

/-- Determinant of `collarToQueueMatrix q lam` equals `∏ j : Fin q, lam ^ (j.1 + 1)`. -/
theorem det_collarToQueueMatrix (q : ℕ) (lam : ℝ) :
    (collarToQueueMatrix q lam).det = ∏ j : Fin q, lam ^ ((j : ℕ) + 1) := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_collarToQueueMatrix q lam)]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [collarToQueueMatrix_apply_le lam le_rfl, Nat.choose_self, Nat.sub_self, pow_zero]
  simp

/-- For `lam ≠ 0`, `collarToQueueMatrix q lam` is invertible (`IsUnit det`). -/
theorem isUnit_det_collarToQueueMatrix (q : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    IsUnit (collarToQueueMatrix q lam).det := by
  rw [det_collarToQueueMatrix, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro j _
  exact pow_ne_zero _ hlam

/-- Saturated parent-average recurrence (`\label{thm:rank}` proof, L949–972):
for all `n : ℕ`, `R A_\lambda^{n+r} x` is a fixed linear combination of
`\Pi_P R A_\lambda^n x` and `R A_\lambda^{n+j} x` for `0 ≤ j < r`. -/
theorem saturated_parentAvg_recurrence (P r : ℕ) [NeZero P] [NeZero r]
    (lam : ℝ) (n : ℕ) (x : EuclideanSpace ℝ (Fin (P * r))) :
    parentAvg P r ((upwindOp (P * r) lam ^ (n + r)) x) =
      lam ^ r • parentShift P (parentAvg P r ((upwindOp (P * r) lam ^ n) x)) -
        ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) •
          parentAvg P r ((upwindOp (P * r) lam ^ (n + j.1)) x) := by
  have hshift_op : upwindOp (P * r) lam + (-(1 - lam)) • (1 : Module.End ℝ _) =
      lam • fineShift (P * r) := by
    rw [upwindOp_eq_smul_add, add_assoc, ← add_smul]
    simp
  have hcomm : Commute (upwindOp (P * r) lam) ((-(1 - lam)) • (1 : Module.End ℝ _)) :=
    (Commute.one_right _).smul_right (-(1 - lam))
  have hpow_lhs : (upwindOp (P * r) lam + (-(1 - lam)) • (1 : Module.End ℝ _)) ^ r =
      (upwindOp (P * r) lam ^ r) +
        ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) •
          (upwindOp (P * r) lam ^ j.1) := by
    rw [hcomm.add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero,
      mul_one, Nat.cast_one, mul_one, add_comm]
    congr 1
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_pow, one_pow, mul_smul_comm, mul_one, smul_mul_assoc,
      (Nat.cast_commute (r.choose j.1) _).symm.eq, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    congr 1
    ring
  have hpow_rhs : (upwindOp (P * r) lam + (-(1 - lam)) • (1 : Module.End ℝ _)) ^ r =
      lam ^ r • (fineShift (P * r) ^ r) := by
    rw [hshift_op, smul_pow]
  have hid := hpow_lhs.symm.trans hpow_rhs
  let z := (upwindOp (P * r) lam ^ n) x
  have hz := congrArg (fun T : Module.End ℝ (EuclideanSpace ℝ (Fin (P * r))) ↦
    parentAvg P r (T z)) hid
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum,
    map_smul] at hz
  have hleft : ∀ j : ℕ, (upwindOp (P * r) lam ^ j) z =
      (upwindOp (P * r) lam ^ (n + j)) x := fun j ↦ by
    rw [← mul_apply_eq_comp, ← pow_add, add_comm j n]
  rw [hleft r, parentAvg_comp_fineShift_pow_r] at hz
  have hsum : ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) •
      parentAvg P r ((upwindOp (P * r) lam ^ j.1) z) =
      ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) •
        parentAvg P r ((upwindOp (P * r) lam ^ (n + j.1)) x) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hleft j.1]
  rw [hsum] at hz
  exact eq_sub_of_add_eq hz

end HelperMapsAndRecurrence

section RankAndAttainment

private noncomputable def shiftObsMatrix (P r L : ℕ) [NeZero P] [NeZero r] :
    Matrix (Fin ((L + 1) * P)) (Fin (P * r)) ℝ :=
  Matrix.of fun row col ↦
    let p := finProdFinEquiv.symm row
    (parentAvgMatrix P r * (fineShiftMatrix (P * r)) ^ (p.1 : ℕ)) p.2 col

private noncomputable def shiftObsMap (P r L : ℕ) [NeZero P] [NeZero r] :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin ((L + 1) * P)) :=
  Matrix.toEuclideanLin (shiftObsMatrix P r L)

private lemma fineShift_pow_eq (N : ℕ) [NeZero N] (t : ℕ) :
    (fineShift N) ^ t = Matrix.toEuclideanLin ((fineShiftMatrix N) ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero]
    ext x i
    simp [Matrix.toEuclideanLin]
  | succ t ih =>
    rw [pow_succ, pow_succ, ih, fineShift_def]
    ext x i
    rw [mul_apply_eq_comp]
    change (((fineShiftMatrix N) ^ t) *ᵥ (fineShiftMatrix N *ᵥ x.ofLp)) i =
      (((fineShiftMatrix N) ^ t * fineShiftMatrix N) *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec]

private lemma shiftObsMap_apply (P r L : ℕ) [NeZero P] [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) (t : Fin (L + 1)) (K : Fin P) :
    (shiftObsMap P r L x).ofLp (finProdFinEquiv (t, K)) =
      (parentAvg P r ((fineShift (P * r) ^ (t : ℕ)) x)).ofLp K := by
  change (shiftObsMatrix P r L *ᵥ x.ofLp) (finProdFinEquiv (t, K)) = _
  rw [Matrix.mulVec, dotProduct]
  have hrow : ∀ col, shiftObsMatrix P r L (finProdFinEquiv (t, K)) col =
      (parentAvgMatrix P r * (fineShiftMatrix (P * r)) ^ (t : ℕ)) K col := fun col ↦ by
    rw [shiftObsMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
  simp_rw [hrow]
  change ((parentAvgMatrix P r * (fineShiftMatrix (P * r)) ^ (t : ℕ)) *ᵥ x.ofLp) K = _
  rw [← Matrix.mulVec_mulVec, parentAvg_def, fineShift_pow_eq]
  rfl

private noncomputable def upwindChangeMatrix (P L : ℕ) (lam : ℝ) :
    Matrix (Fin ((L + 1) * P)) (Fin ((L + 1) * P)) ℝ :=
  Matrix.of fun row col ↦
    let p := finProdFinEquiv.symm row
    let q := finProdFinEquiv.symm col
    if p.2 = q.2 ∧ (q.1 : ℕ) ≤ (p.1 : ℕ) then
      (Nat.choose p.1 q.1 : ℝ) * (1 - lam) ^ ((p.1 : ℕ) - (q.1 : ℕ)) * lam ^ (q.1 : ℕ)
    else 0

private lemma isLowerTriangular_upwindChangeMatrix (P L : ℕ) (lam : ℝ) :
    (upwindChangeMatrix P L lam).IsLowerTriangular := by
  intro row col hlt
  have hlt_val : (row : ℕ) < (col : ℕ) := hlt
  let p := finProdFinEquiv.symm row
  let q := finProdFinEquiv.symm col
  have hp : finProdFinEquiv p = row := Equiv.apply_symm_apply finProdFinEquiv row
  have hq : finProdFinEquiv q = col := Equiv.apply_symm_apply finProdFinEquiv col
  have hval : p.2.1 + P * p.1.1 < q.2.1 + P * q.1.1 := by
    change (finProdFinEquiv p).1 < (finProdFinEquiv q).1
    rw [hp, hq]
    exact hlt_val
  simp only [upwindChangeMatrix, Matrix.of_apply]
  refine ite_eq_right_iff.mpr fun ⟨hK, hts⟩ ↦ False.elim ?_
  have hle : q.1.1 ≤ p.1.1 := hts
  have hKval : p.2.1 = q.2.1 := congrArg Fin.val hK
  nlinarith

private lemma det_upwindChangeMatrix_ne_zero (P L : ℕ) {lam : ℝ} (hlam : lam ≠ 0) :
    (upwindChangeMatrix P L lam).det ≠ 0 := by
  rw [(isLowerTriangular_upwindChangeMatrix P L lam).det_ne_zero_iff]
  intro i
  simp only [Matrix.diag, upwindChangeMatrix, Matrix.of_apply, le_rfl, and_self, ↓reduceIte,
    Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one, one_mul]
  exact pow_ne_zero _ hlam

private lemma obsMap_eq_comp_shiftObsMap (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    obsMap P r L lam = (upwindChangeMatrix P L lam).toEuclideanLin ∘ₗ shiftObsMap P r L := by
  ext x row
  rcases finProdFinEquiv.surjective row with ⟨⟨t, K⟩, rfl⟩
  rw [obsMap_apply, LinearMap.comp_apply, upwindOp_pow_eq_sum]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, map_sum, map_smul]
  change _ = (upwindChangeMatrix P L lam *ᵥ (shiftObsMap P r L x).ofLp) (finProdFinEquiv (t, K))
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv finProdFinEquiv _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  have hinner : ∀ s : Fin (L + 1),
      ∑ K' : Fin P,
        upwindChangeMatrix P L lam (finProdFinEquiv (t, K)) (finProdFinEquiv (s, K')) *
          (shiftObsMap P r L x).ofLp (finProdFinEquiv (s, K')) =
        if (s : ℕ) ≤ (t : ℕ) then
          (Nat.choose t.1 s.1 : ℝ) * (1 - lam) ^ (t.1 - s.1) * lam ^ s.1 *
            (parentAvg P r ((fineShift (P * r) ^ s.1) x)).ofLp K
        else 0 := by
    intro s
    rw [Finset.sum_eq_single K]
    · rw [upwindChangeMatrix, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
        shiftObsMap_apply]
      by_cases hst : (s : ℕ) ≤ (t : ℕ)
      · simp [hst, mul_assoc]
      · simp [hst]
    · intro K' _ hK'
      rw [upwindChangeMatrix, Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      simp [hK'.symm]
    · intro hm; exact absurd (Finset.mem_univ K) hm
  simp_rw [hinner]
  have hsub : Finset.range (t.1 + 1) ⊆ Finset.range (L + 1) := by
    intro s hs
    rw [Finset.mem_range] at hs ⊢
    omega
  rw [← Finset.sum_range (f := fun s ↦
    if s ≤ t.1 then (Nat.choose t.1 s : ℝ) * (1 - lam) ^ (t.1 - s) * lam ^ s *
      (parentAvg P r ((fineShift (P * r) ^ s) x)).ofLp K
    else 0)]
  rw [← Finset.sum_subset hsub (fun s _ hs ↦ by
    rw [Finset.mem_range] at hs
    simp [show ¬ s ≤ t.1 by omega])]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  simp [Nat.lt_succ_iff.mp hs]

private lemma obsMap_eq_zero_iff_shiftObsMap_eq_zero (P r L : ℕ) [NeZero P] [NeZero r]
    {lam : ℝ} (hlam : lam ≠ 0) (x : EuclideanSpace ℝ (Fin (P * r))) :
    obsMap P r L lam x = 0 ↔ shiftObsMap P r L x = 0 := by
  have hdet := det_upwindChangeMatrix_ne_zero P L hlam
  let E := (upwindChangeMatrix P L lam).toEuclideanCLE hdet
  have hcomp : obsMap P r L lam x = E (shiftObsMap P r L x) := by
    change obsMap P r L lam x =
      (upwindChangeMatrix P L lam).toEuclideanCLE hdet (shiftObsMap P r L x)
    rw [Matrix.toEuclideanCLE_apply, obsMap_eq_comp_shiftObsMap, LinearMap.comp_apply]
  rw [hcomp]
  exact E.map_eq_zero_iff

private noncomputable def diffBlock (P r : ℕ) [NeZero P] [NeZero r] (t : ℕ) :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin P) :=
  (r : ℝ) • (parentAvg P r ∘ₗ (fineShift (P * r) ^ (t + 1)) -
    parentAvg P r ∘ₗ (fineShift (P * r) ^ t))

private lemma upwindOp_one_eq_fineShift (N : ℕ) [NeZero N] : upwindOp N 1 = fineShift N := by
  ext x i
  simp [upwindOp_apply, fineShift_apply]

private lemma diffBlock_eq_neg_periodicDiff (P r : ℕ) [NeZero P] [NeZero r] (t : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    diffBlock P r t x = - periodicDiff P (outflowFlux P r 1 t x) := by
  have hstep := parentAvg_upwindOp_succ P r 1 t x
  rw [upwindOp_one_eq_fineShift] at hstep
  have hdiff : parentAvg P r ((fineShift (P * r) ^ (t + 1)) x) -
      parentAvg P r ((fineShift (P * r) ^ t) x) =
      - ((r : ℝ)⁻¹ • periodicDiff P (outflowFlux P r 1 t x)) := by
    rw [hstep]; abel
  change (r : ℝ) • (parentAvg P r ((fineShift (P * r) ^ (t + 1)) x) -
    parentAvg P r ((fineShift (P * r) ^ t) x)) = _
  rw [hdiff, smul_neg, smul_smul]
  have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  rw [mul_inv_cancel₀ hr0, one_smul]

private lemma diffBlock_apply (P r : ℕ) [NeZero P] [NeZero r] {t : ℕ} (ht : t < r)
    (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) :
    (diffBlock P r t x).ofLp K =
      x.ofLp (finProdFinEquiv (K - 1, ⟨r - 1 - t, by have := NeZero.pos r; omega⟩)) -
        x.ofLp (finProdFinEquiv (K, ⟨r - 1 - t, by have := NeZero.pos r; omega⟩)) := by
  rw [diffBlock_eq_neg_periodicDiff, PiLp.neg_apply, periodicDiff_apply, outflowFlux_apply,
    outflowFlux_apply, upwindOp_one_eq_fineShift]
  have hrm : r - 1 < r := Nat.sub_lt (NeZero.pos r) Nat.one_pos
  have h1 := fineShift_pow_finProdFinEquiv_of_le P r x K ⟨r - 1, hrm⟩ t (Nat.le_pred_of_lt ht)
  have h2 :=
    fineShift_pow_finProdFinEquiv_of_le P r x (K - 1) ⟨r - 1, hrm⟩ t (Nat.le_pred_of_lt ht)
  rw [h1, h2]
  ring

private lemma sum_fin_eq_zero_add_collar {r q : ℕ} [NeZero r] (hqr : q ≤ r - 1)
    (g : Fin r → ℝ) (hother : ∀ j : Fin r, j ≠ 0 → ¬ r - 1 - j.1 < q → g j = 0) :
    ∑ j : Fin r, g j =
      g 0 + ∑ t : Fin q, g ⟨r - 1 - t.1, by have hrp := NeZero.pos r; omega⟩ := by
  have hrp : 0 < r := NeZero.pos r
  let jfun : Fin q → Fin r := fun t ↦ ⟨r - 1 - t.1, by omega⟩
  let S_col : Finset (Fin r) := Finset.univ.image jfun
  have hjfun_inj : ∀ t₁ ∈ (Finset.univ : Finset (Fin q)),
      ∀ t₂ ∈ (Finset.univ : Finset (Fin q)), jfun t₁ = jfun t₂ → t₁ = t₂ := fun t₁ _ t₂ _ heq ↦
    Fin.ext (by have hv := congrArg Fin.val heq; simp only [jfun] at hv; omega)
  have h0_not_mem : (0 : Fin r) ∉ S_col := by
    simp only [S_col, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro t heq
    have hv := congrArg Fin.val heq
    simp only [jfun, Fin.val_zero] at hv
    omega
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ (0 : Fin r))]
  congr 1
  have hsub : ∑ j ∈ S_col, g j = ∑ j ∈ Finset.univ.erase 0, g j := by
    refine Finset.sum_subset (Finset.subset_erase.mpr ⟨Finset.subset_univ _, h0_not_mem⟩) ?_
    intro j hj hjS
    rw [Finset.mem_erase] at hj
    refine hother j hj.1 fun hlt ↦ hjS ?_
    simp only [S_col, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨r - 1 - j.1, hlt⟩, Fin.ext (by simp [jfun]; omega)⟩
  rw [← hsub, Finset.sum_image hjfun_inj]

private noncomputable def compressedMap (P r q : ℕ) [NeZero P] [NeZero r] :
    EuclideanSpace ℝ (Fin (P * r)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P + q * (P - 1))) where
  toFun x := WithLp.toLp 2 (Fin.append (parentAvg P r x).ofLp fun idx : Fin (q * (P - 1)) ↦
    let p := finProdFinEquiv.symm idx
    (anchorDrop P (diffBlock P r p.1.1 x)).ofLp p.2)
  map_add' x y := by
    ext i
    refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_smul' c x := by
    ext i
    refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

private lemma compressedMap_apply_left (P r q : ℕ) [NeZero P] [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) (K : Fin P) :
    (compressedMap P r q x).ofLp (Fin.castAdd (q * (P - 1)) K) = (parentAvg P r x).ofLp K := by
  dsimp [compressedMap]
  rw [Fin.append_left]

private lemma compressedMap_apply_right (P r q : ℕ) [NeZero P] [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) (t : Fin q) (K : Fin (P - 1)) :
    (compressedMap P r q x).ofLp (Fin.natAdd P (finProdFinEquiv (t, K))) =
      (anchorDrop P (diffBlock P r t.1 x)).ofLp K := by
  dsimp [compressedMap]
  rw [Fin.append_right, Equiv.symm_apply_apply]

private lemma compressedMap_eq_zero_iff (P r q : ℕ) [NeZero P] [NeZero r]
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    compressedMap P r q x = 0 ↔
      parentAvg P r x = 0 ∧ ∀ t : Fin q, anchorDrop P (diffBlock P r t.1 x) = 0 := by
  constructor
  · intro hx
    refine ⟨?_, fun t ↦ ?_⟩
    · ext K
      have hK := congrArg (fun w : EuclideanSpace ℝ (Fin (P + q * (P - 1))) ↦
        w.ofLp (Fin.castAdd (q * (P - 1)) K)) hx
      rw [compressedMap_apply_left, PiLp.zero_apply] at hK
      exact hK
    · ext K
      have hK := congrArg (fun w : EuclideanSpace ℝ (Fin (P + q * (P - 1))) ↦
        w.ofLp (Fin.natAdd P (finProdFinEquiv (t, K)))) hx
      rw [compressedMap_apply_right, PiLp.zero_apply] at hK
      exact hK
  · rintro ⟨hR, hD⟩
    ext i
    refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
    · rw [compressedMap_apply_left, hR]; simp
    · rcases finProdFinEquiv.surjective idx with ⟨⟨t, K⟩, rfl⟩
      rw [compressedMap_apply_right, hD t]; simp

private lemma ker_compressedMap_eq_ker_shiftObsMap (P r L : ℕ) [NeZero P] [NeZero r] :
    LinearMap.ker (compressedMap P r (min L (r - 1))) =
      LinearMap.ker (shiftObsMap P r L) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, compressedMap_eq_zero_iff]
  constructor
  · rintro ⟨hR, hD⟩
    have hD_full : ∀ t : Fin (min L (r - 1)), diffBlock P r t.1 x = 0 := by
      intro t
      have hsum : ∑ K : Fin P, (diffBlock P r t.1 x).ofLp K = 0 := by
        simp_rw [diffBlock_eq_neg_periodicDiff, PiLp.neg_apply, Finset.sum_neg_distrib,
          sum_periodicDiff, neg_zero]
      rw [← anchorLift_anchorDrop_of_sum_eq_zero hsum, hD t, map_zero]
    have hq_zero : ∀ t ≤ min L (r - 1),
        parentAvg P r ((fineShift (P * r) ^ t) x) = 0 := by
      intro t
      induction t with
      | zero =>
        intro _
        simpa [pow_zero] using hR
      | succ t ih =>
        intro ht
        have htq : t < min L (r - 1) := ht
        have hstep : diffBlock P r t x = 0 := hD_full ⟨t, htq⟩
        have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
        have hsub : parentAvg P r ((fineShift (P * r) ^ (t + 1)) x) -
            parentAvg P r ((fineShift (P * r) ^ t) x) = 0 := by
          change (r : ℝ) • (parentAvg P r ((fineShift (P * r) ^ (t + 1)) x) -
            parentAvg P r ((fineShift (P * r) ^ t) x)) = 0 at hstep
          exact (smul_eq_zero_iff_right hr0).mp hstep
        rw [sub_eq_zero, ih (Nat.le_of_lt htq)] at hsub
        exact hsub
    have hall : ∀ t : Fin (L + 1), parentAvg P r ((fineShift (P * r) ^ t.1) x) = 0 := by
      intro t
      by_cases hLr : L ≤ r - 1
      · exact hq_zero t.1 (by omega)
      · have hmin : min L (r - 1) = r - 1 := by omega
        have hr_lt : ∀ m : ℕ, m ≤ L → parentAvg P r ((fineShift (P * r) ^ m) x) = 0 := by
          intro m
          induction m using Nat.strong_induction_on with
          | ind m ih =>
            intro hmL
            by_cases hmr : m ≤ r - 1
            · exact hq_zero m (by rw [hmin]; exact hmr)
            · have hm_ge_r : r ≤ m := by omega
              have hr_pos : 0 < r := NeZero.pos r
              let s := m - r
              have hs_lt : s < m := by omega
              have hms : m = s + r := by omega
              rw [hms, add_comm s r, pow_add, mul_apply_eq_comp,
                parentAvg_comp_fineShift_pow_r, ih s hs_lt (by omega), map_zero]
        exact hr_lt t.1 (Nat.lt_succ_iff.mp t.isLt)
    ext row
    rcases finProdFinEquiv.surjective row with ⟨⟨t, K⟩, rfl⟩
    rw [shiftObsMap_apply, hall t]
    simp
  · intro hx
    have hshift : ∀ t : Fin (L + 1), parentAvg P r ((fineShift (P * r) ^ t.1) x) = 0 := by
      intro t
      ext K
      have hK := congrArg (fun w : EuclideanSpace ℝ (Fin ((L + 1) * P)) ↦
        w.ofLp (finProdFinEquiv (t, K))) hx
      simpa [shiftObsMap_apply] using hK
    refine ⟨?_, fun t ↦ ?_⟩
    · simpa [pow_zero] using hshift 0
    · have ht1 : t.1 + 1 < L + 1 := by omega
      have ht0 : t.1 < L + 1 := by omega
      have hdiff : diffBlock P r t.1 x = 0 := by
        change (r : ℝ) • (parentAvg P r ((fineShift (P * r) ^ (t.1 + 1)) x) -
          parentAvg P r ((fineShift (P * r) ^ t.1) x)) = 0
        rw [hshift ⟨t.1 + 1, ht1⟩, hshift ⟨t.1, ht0⟩, sub_self, smul_zero]
      rw [hdiff, map_zero]

private lemma surjective_compressedMap (P r q : ℕ) [NeZero P] [NeZero r]
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hq : q ≤ r - 1) :
    Function.Surjective (compressedMap P r q) := by
  intro y
  let a : Fin P → ℝ := fun K ↦ y.ofLp (Fin.castAdd (q * (P - 1)) K)
  let b : Fin q → Fin (P - 1) → ℝ := fun t K ↦
    y.ofLp (Fin.natAdd P (finProdFinEquiv (t, K)))
  let cVal : Fin P → Fin q → ℝ := fun K t ↦
    - ∑ s : Fin (P - 1), if (s : ℕ) < (K : ℕ) then b t s else 0
  let x : EuclideanSpace ℝ (Fin (P * r)) := WithLp.toLp 2 fun idx ↦
    let p := finProdFinEquiv.symm idx
    if p.2 = 0 then (r : ℝ) * a p.1 - ∑ t : Fin q, cVal p.1 t
    else if h : r - 1 - p.2.1 < q then cVal p.1 ⟨r - 1 - p.2.1, h⟩
    else 0
  refine ⟨x, ?_⟩
  have hx_at : ∀ K j, x.ofLp (finProdFinEquiv (K, j)) =
      if j = 0 then (r : ℝ) * a K - ∑ t : Fin q, cVal K t
      else if h : r - 1 - j.1 < q then cVal K ⟨r - 1 - j.1, h⟩
      else 0 := fun K j ↦ by
    dsimp [x]
    rw [Equiv.symm_apply_apply]
  have hx_collar : ∀ (K : Fin P) (t : Fin q),
      x.ofLp (finProdFinEquiv (K, ⟨r - 1 - t.1, by omega⟩)) = cVal K t := by
    intro K t
    rw [hx_at]
    have hne : (⟨r - 1 - t.1, by omega⟩ : Fin r) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hlt : r - 1 - (⟨r - 1 - t.1, by omega⟩ : Fin r).1 < q := by dsimp; omega
    have hfin : (⟨r - 1 - (⟨r - 1 - t.1, by omega⟩ : Fin r).1, hlt⟩ : Fin q) = t :=
      Fin.ext (by dsimp; omega)
    simp only [hne, ↓reduceIte, hlt, ↓reduceDIte, hfin]
  have hR : ∀ K : Fin P, (parentAvg P r x).ofLp K = a K := by
    intro K
    rw [parentAvg_apply]
    have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    have hsum := sum_fin_eq_zero_add_collar hq (fun j ↦ x.ofLp (finProdFinEquiv (K, j)))
      fun j hj0 hjq ↦ by
        rw [hx_at]
        simp only [hj0, ↓reduceIte, hjq, ↓reduceDIte]
    rw [hsum, hx_at]
    simp only [↓reduceIte]
    have hcol : ∑ t : Fin q, x.ofLp (finProdFinEquiv (K, ⟨r - 1 - t.1, by omega⟩)) =
        ∑ t : Fin q, cVal K t := Finset.sum_congr rfl fun t _ ↦ hx_collar K t
    rw [hcol]
    field_simp [hr0]
    ring
  have hD : ∀ (t : Fin q) (K : Fin (P - 1)),
      (anchorDrop P (diffBlock P r t.1 x)).ofLp K = b t K := by
    intro t K
    rw [anchorDrop_apply, diffBlock_apply P r (by omega)]
    let K1 : Fin P := ⟨K.1 + 1, by omega⟩
    have hK1_pos : 0 < K1.1 := by simp [K1]
    have hK1_pred : ((K1 - 1 : Fin P) : ℕ) = K.1 := by
      rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (Nat.ne_of_gt hK1_pos))]
      simp [K1]
    rw [hx_collar (K1 - 1) t, hx_collar K1 t]
    simp only [cVal, hK1_pred, K1]
    have hdiff_sum :
        (- ∑ s : Fin (P - 1), if (s : ℕ) < K.1 then b t s else 0) -
          (- ∑ s : Fin (P - 1), if (s : ℕ) < K.1 + 1 then b t s else 0) =
          ∑ s : Fin (P - 1),
            ((if (s : ℕ) < K.1 + 1 then b t s else 0) -
              (if (s : ℕ) < K.1 then b t s else 0)) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hdiff_sum, Finset.sum_eq_single K]
    · simp
    · intro s _ hs
      have hne : (s : ℕ) ≠ K.1 := Fin.val_ne_of_ne hs
      by_cases hlt : (s : ℕ) < K.1
      · have hlt1 : (s : ℕ) < K.1 + 1 := by omega
        simp [hlt, hlt1]
      · have hlt1 : ¬ (s : ℕ) < K.1 + 1 := by omega
        simp [hlt, hlt1]
    · intro hm; exact absurd (Finset.mem_univ K) hm
  ext i
  refine Fin.addCases (fun K ↦ ?_) (fun idx ↦ ?_) i
  · rw [compressedMap_apply_left, hR K]
  · rcases finProdFinEquiv.surjective idx with ⟨⟨t, K⟩, rfl⟩
    rw [compressedMap_apply_right, hD t K]

/-- Exact operator range dimension of `obsMap`:
$\dim \mathrm{range}(\mathcal{O}_L) = P + (P - 1)\min\{L, r - 1\}$ for all $\lambda > 0$
(generalizing the paper's $0 < \lambda \le 1$ range). -/
theorem finrank_range_obsMap (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam) :
    Module.finrank ℝ (LinearMap.range (obsMap P r L lam)) = P + (P - 1) * min L (r - 1) := by
  have hdet := det_upwindChangeMatrix_ne_zero P L hlam₀.ne'
  let E := (upwindChangeMatrix P L lam).toEuclideanCLE hdet
  have hrange_obs :
      LinearMap.range (obsMap P r L lam) =
        Submodule.map E.toLinearMap (LinearMap.range (shiftObsMap P r L)) := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨shiftObsMap P r L x, ⟨x, rfl⟩, ?_⟩
      change (upwindChangeMatrix P L lam).toEuclideanCLE hdet (shiftObsMap P r L x) = _
      rw [Matrix.toEuclideanCLE_apply, obsMap_eq_comp_shiftObsMap, LinearMap.comp_apply]
    · rintro ⟨w, ⟨x, rfl⟩, rfl⟩
      refine ⟨x, ?_⟩
      change _ = (upwindChangeMatrix P L lam).toEuclideanCLE hdet (shiftObsMap P r L x)
      rw [Matrix.toEuclideanCLE_apply, obsMap_eq_comp_shiftObsMap, LinearMap.comp_apply]
  have hfin_eq :
      Module.finrank ℝ (LinearMap.range (obsMap P r L lam)) =
        Module.finrank ℝ (LinearMap.range (shiftObsMap P r L)) := by
    rw [hrange_obs]
    exact LinearEquiv.finrank_map_eq E.toLinearEquiv (LinearMap.range (shiftObsMap P r L))
  let q := min L (r - 1)
  have hker_eq := ker_compressedMap_eq_ker_shiftObsMap P r L
  have h1 := (shiftObsMap P r L).finrank_range_add_finrank_ker
  have h2 := (compressedMap P r q).finrank_range_add_finrank_ker
  rw [hker_eq] at h2
  have hfin_comp :
      Module.finrank ℝ (LinearMap.range (shiftObsMap P r L)) =
        Module.finrank ℝ (LinearMap.range (compressedMap P r q)) := by omega
  have hrange_top : LinearMap.range (compressedMap P r q) = ⊤ :=
    LinearMap.range_eq_top.mpr (surjective_compressedMap P r q hP hr (min_le_right L (r - 1)))
  rw [hfin_eq, hfin_comp, hrange_top, finrank_top, finrank_euclideanSpace_fin]
  ring

/-- Exact rank of the finite-horizon observation matrix:
$\mathrm{rank}(\mathcal{O}_L) = P + (P - 1)\min\{L, r - 1\}$ for all $\lambda > 0$. -/
theorem obsMatrix_rank (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam) :
    (obsMatrix P r L lam).rank = P + (P - 1) * min L (r - 1) := by
  rw [Matrix.rank_eq_finrank_range_toEuclideanLin, ← obsMap_def]
  exact finrank_range_obsMap P r L lam hP hr hlam₀

/-- Centralized continuous encoder lower bound:
any continuous centralized encoder $M : \Omega \to \mathbb{R}^d$ on a nonempty open set
$\Omega$ from which $\mathcal{O}_L x$ is decoded alongside $R x$ satisfies
$(P - 1)\min\{L, r - 1\} \le d$ (valid for all $\lambda > 0$). -/
theorem centralized_encoder_lower_bound (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (P * r)))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (M : EuclideanSpace ℝ (Fin (P * r)) → EuclideanSpace ℝ (Fin d)) (hM_cont : ContinuousOn M Ω)
    (G : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin ((L + 1) * P)))
    (hG : ∀ x ∈ Ω, obsMap P r L lam x = G (parentAvg P r x, M x)) :
    (P - 1) * min L (r - 1) ≤ d := by
  have hle := continuousEncoder_rank_le (obsMap P r L lam) (parentAvg P r)
    ⟨Ω, Set.Subset.rfl, hΩ_open, hΩ_ne⟩ M hM_cont G hG
  have hr_obs := finrank_range_obsMap P r L lam hP hr hlam₀
  have hr_R : Module.finrank ℝ (LinearMap.range (parentAvg P r)) ≤ P := by
    calc Module.finrank ℝ (LinearMap.range (parentAvg P r))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin P)) := Submodule.finrank_le _
      _ = P := finrank_euclideanSpace_fin
  omega

/-- Attained-image decoder form of `centralized_encoder_lower_bound`. -/
theorem centralized_encoder_lower_bound_on_image (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam) {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (P * r)))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (M : EuclideanSpace ℝ (Fin (P * r)) → EuclideanSpace ℝ (Fin d)) (hM_cont : ContinuousOn M Ω)
    (G : {q : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin d) //
        ∃ x ∈ Ω, q = (parentAvg P r x, M x)} → EuclideanSpace ℝ (Fin ((L + 1) * P)))
    (hG : ∀ (x : EuclideanSpace ℝ (Fin (P * r))) (hx : x ∈ Ω),
      obsMap P r L lam x = G ⟨(parentAvg P r x, M x), x, hx, rfl⟩) :
    (P - 1) * min L (r - 1) ≤ d := by
  have hle := continuousEncoder_rank_le_on_image (obsMap P r L lam) (parentAvg P r)
    ⟨Ω, Set.Subset.rfl, hΩ_open, hΩ_ne⟩ M hM_cont G hG
  have hr_obs := finrank_range_obsMap P r L lam hP hr hlam₀
  have hr_R : Module.finrank ℝ (LinearMap.range (parentAvg P r)) ≤ P := by
    calc Module.finrank ℝ (LinearMap.range (parentAvg P r))
        ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin P)) := Submodule.finrank_le _
      _ = P := finrank_euclideanSpace_fin
  omega

private noncomputable def parentLift (P r : ℕ) (K : Fin P) :
    EuclideanSpace ℝ (Fin r) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P * r)) where
  toFun v := WithLp.toLp 2 fun idx ↦
    let p := finProdFinEquiv.symm idx
    if p.1 = K then v.ofLp p.2 else 0
  map_add' v₁ v₂ := by
    ext idx
    dsimp
    by_cases h : (finProdFinEquiv.symm idx).1 = K <;>
      simp only [h, ↓reduceIte, add_zero]
  map_smul' c v := by
    ext idx
    dsimp
    by_cases h : (finProdFinEquiv.symm idx).1 = K <;>
      simp only [h, ↓reduceIte, mul_zero]

private lemma parentLift_apply (P r : ℕ) (K : Fin P) (v : EuclideanSpace ℝ (Fin r))
    (J : Fin P) (j : Fin r) :
    (parentLift P r K v).ofLp (finProdFinEquiv (J, j)) = if J = K then v.ofLp j else 0 := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv (J, j))).1 = K then
    v.ofLp (finProdFinEquiv.symm (finProdFinEquiv (J, j))).2 else 0) = _
  rw [Equiv.symm_apply_apply]

/-- Product-local continuous encoder lower bound (factorization form):
if $\mathcal{O}_L x$ factors through $(R x, M_0(x_0), \dots, M_{P-1}(x_{P-1}))$ on a product of
nonempty open sets $\Omega_K \subset \mathbb{R}^r$, then $\min\{L, r - 1\} \le m_K$ for every
$K$ (valid for all $r \ge 1$ and $\lambda > 0$). -/
theorem productLocal_encoder_lower_bound_of_factor (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hlam₀ : 0 < lam)
    (Ω_K : Fin P → Set (EuclideanSpace ℝ (Fin r)))
    (hΩ_K : ∀ K : Fin P, IsOpen (Ω_K K) ∧ (Ω_K K).Nonempty)
    (m : Fin P → ℕ)
    (M_K : ∀ K : Fin P, EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin (m K)))
    (hM_cont : ∀ K : Fin P, ContinuousOn (M_K K) (Ω_K K))
    (hfac : ∀ x y : EuclideanSpace ℝ (Fin (P * r)),
      (∀ K, parentSlice P r K x ∈ Ω_K K) → (∀ K, parentSlice P r K y ∈ Ω_K K) →
      parentAvg P r x = parentAvg P r y →
      (∀ K, M_K K (parentSlice P r K x) = M_K K (parentSlice P r K y)) →
      obsMap P r L lam x = obsMap P r L lam y) :
    ∀ K : Fin P, min L (r - 1) ≤ m K := by
  intro K
  set q := min L (r - 1)
  by_cases hq0 : q = 0
  · simp [hq0]
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq0
  have hqr : q ≤ r - 1 := min_le_right L (r - 1)
  have hqL : q ≤ L := min_le_left L (r - 1)
  by_contra hlt
  have hmk : m K < q := by omega
  choose u hu using fun J : Fin P ↦ (hΩ_K J).2
  let xBar : EuclideanSpace ℝ (Fin (P * r)) := WithLp.toLp 2 fun idx ↦
    let p := finProdFinEquiv.symm idx
    (u p.1).ofLp p.2
  have hxBar_mem : ∀ J : Fin P, parentSlice P r J xBar ∈ Ω_K J := by
    intro J
    have hslice : parentSlice P r J xBar = u J := by
      ext j
      rw [parentSlice_apply]
      change (u (finProdFinEquiv.symm (finProdFinEquiv (J, j))).1).ofLp
        (finProdFinEquiv.symm (finProdFinEquiv (J, j))).2 = (u J).ofLp j
      rw [Equiv.symm_apply_apply]
    rw [hslice]
    exact hu J
  let pert : EuclideanSpace ℝ (Fin q) →ₗ[ℝ] EuclideanSpace ℝ (Fin r) :=
    { toFun := fun ξ ↦ WithLp.toLp 2 fun j : Fin r ↦
        if j = 0 then - ∑ l : Fin q, ξ.ofLp l
        else if h : r - 1 - j.1 < q then ξ.ofLp ⟨r - 1 - j.1, h⟩
        else 0
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext j
        dsimp
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte, Finset.sum_add_distrib]; ring
        · by_cases hjq : r - 1 - j.1 < q
          · simp only [hj0, ↓reduceIte, hjq, ↓reduceDIte]
          · simp only [hj0, ↓reduceIte, hjq, ↓reduceDIte, add_zero]
      map_smul' := fun c ξ ↦ by
        ext j
        dsimp
        by_cases hj0 : j = 0
        · simp only [hj0, ↓reduceIte]; rw [← Finset.mul_sum]; ring
        · by_cases hjq : r - 1 - j.1 < q
          · simp only [hj0, ↓reduceIte, hjq, ↓reduceDIte]
          · simp only [hj0, ↓reduceIte, hjq, ↓reduceDIte, mul_zero] }
  let xFam : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (P * r)) :=
    fun ξ ↦ xBar + parentLift P r K (pert ξ)
  have hpert_at_collar : ∀ (ξ : EuclideanSpace ℝ (Fin q)) (l : Fin q),
      (pert ξ).ofLp ⟨r - 1 - l.1, by have hrp := NeZero.pos r; omega⟩ = ξ.ofLp l := by
    intro ξ l
    have hne : (⟨r - 1 - l.1, by have hrp := NeZero.pos r; omega⟩ : Fin r) ≠ 0 := by
      intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
    have hlt : r - 1 - (⟨r - 1 - l.1, by have hrp := NeZero.pos r; omega⟩ : Fin r).1 < q := by
      dsimp; omega
    have hfin : (⟨r - 1 - (⟨r - 1 - l.1, by
        have hrp := NeZero.pos r; omega⟩ : Fin r).1, hlt⟩ : Fin q) = l :=
      Fin.ext (by dsimp; omega)
    dsimp [pert]
    simp only [hne, ↓reduceIte, hlt, ↓reduceDIte, hfin]
  have hpert_sum : ∀ ξ : EuclideanSpace ℝ (Fin q), ∑ j : Fin r, (pert ξ).ofLp j = 0 := by
    intro ξ
    have hsum := sum_fin_eq_zero_add_collar hqr (fun j ↦ (pert ξ).ofLp j) fun j hj0 hjq ↦ by
      dsimp [pert]
      simp only [hj0, ↓reduceIte, hjq, ↓reduceDIte]
    rw [hsum]
    have h0 : (pert ξ).ofLp 0 = - ∑ l : Fin q, ξ.ofLp l := by dsimp [pert]
    have hcol : ∑ l : Fin q, (pert ξ).ofLp
        ⟨r - 1 - l.1, by have hrp := NeZero.pos r; omega⟩ = ∑ l : Fin q, ξ.ofLp l :=
      Finset.sum_congr rfl fun l _ ↦ hpert_at_collar ξ l
    rw [h0, hcol, neg_add_cancel]
  have hslice_other : ∀ {J : Fin P}, J ≠ K → ∀ ξ,
      parentSlice P r J (xFam ξ) = parentSlice P r J xBar := by
    intro J hJK ξ
    ext j
    rw [parentSlice_apply, parentSlice_apply, PiLp.add_apply, parentLift_apply]
    simp only [hJK, ↓reduceIte, add_zero]
  have hslice_K : ∀ ξ,
      parentSlice P r K (xFam ξ) = parentSlice P r K xBar + pert ξ := by
    intro ξ
    ext j
    rw [parentSlice_apply, PiLp.add_apply, PiLp.add_apply, parentSlice_apply, parentLift_apply]
    simp only [↓reduceIte]
  have hR_const : ∀ ξ, parentAvg P r (xFam ξ) = parentAvg P r xBar := by
    intro ξ
    ext J
    rw [map_add, PiLp.add_apply, parentAvg_apply P r (parentLift P r K (pert ξ)) J]
    by_cases hJK : J = K
    · subst hJK
      have hsum : ∑ j : Fin r, (parentLift P r J (pert ξ)).ofLp (finProdFinEquiv (J, j)) =
          ∑ j : Fin r, (pert ξ).ofLp j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [parentLift_apply]; simp only [↓reduceIte]
      rw [hsum, hpert_sum, mul_zero, add_zero]
    · have hsum : ∑ j : Fin r, (parentLift P r K (pert ξ)).ofLp (finProdFinEquiv (J, j)) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [parentLift_apply]; simp only [hJK, ↓reduceIte]
      rw [hsum, mul_zero, add_zero]
  let ψ : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin r) :=
    fun ξ ↦ parentSlice P r K xBar + pert ξ
  have hψ_cont : Continuous ψ :=
    continuous_const.add (LinearMap.continuous_of_finiteDimensional pert)
  let B : Set (EuclideanSpace ℝ (Fin q)) := ψ ⁻¹' (Ω_K K)
  have hB_open : IsOpen B := (hΩ_K K).1.preimage hψ_cont
  have h0_B : (0 : EuclideanSpace ℝ (Fin q)) ∈ B := by
    change parentSlice P r K xBar + pert 0 ∈ Ω_K K
    simpa [map_zero, add_zero] using hxBar_mem K
  have hB_ne : B.Nonempty := ⟨0, h0_B⟩
  let f : EuclideanSpace ℝ (Fin q) → EuclideanSpace ℝ (Fin (m K)) := fun ξ ↦ M_K K (ψ ξ)
  have hf_cont : ContinuousOn f B :=
    (hM_cont K).comp hψ_cont.continuousOn fun ξ hξ ↦ hξ
  have hf_inj : Set.InjOn f B := by
    intro ξ₁ hξ₁ ξ₂ hξ₂ heq
    have hmem₁ : ∀ J, parentSlice P r J (xFam ξ₁) ∈ Ω_K J := by
      intro J
      by_cases hJK : J = K
      · subst hJK; rw [hslice_K]; exact hξ₁
      · rw [hslice_other hJK]; exact hxBar_mem J
    have hmem₂ : ∀ J, parentSlice P r J (xFam ξ₂) ∈ Ω_K J := by
      intro J
      by_cases hJK : J = K
      · subst hJK; rw [hslice_K]; exact hξ₂
      · rw [hslice_other hJK]; exact hxBar_mem J
    have hM_eq : ∀ J, M_K J (parentSlice P r J (xFam ξ₁)) =
        M_K J (parentSlice P r J (xFam ξ₂)) := by
      intro J
      by_cases hJK : J = K
      · subst hJK; simpa [f, ψ, hslice_K] using heq
      · rw [hslice_other hJK, hslice_other hJK]
    have hobs : obsMap P r L lam (xFam ξ₁) = obsMap P r L lam (xFam ξ₂) :=
      hfac (xFam ξ₁) (xFam ξ₂) hmem₁ hmem₂ (by rw [hR_const, hR_const]) hM_eq
    let dVec := xFam ξ₁ - xFam ξ₂
    have hd_obs : obsMap P r L lam dVec = 0 := by
      rw [map_sub, sub_eq_zero]
      exact hobs
    have hd_shift : shiftObsMap P r L dVec = 0 :=
      (obsMap_eq_zero_iff_shiftObsMap_eq_zero P r L hlam₀.ne' dVec).mp hd_obs
    have hd_eq : dVec = parentLift P r K (pert (ξ₁ - ξ₂)) := by
      simp only [dVec, xFam, map_sub]
      abel
    have hK_ne : K - 1 ≠ K := by
      intro h
      have h10 : (1 : Fin P) = 0 := by
        have h' := congrArg (K - ·) h
        simpa using h'.symm
      have hv := congrArg Fin.val h10
      rw [Fin.val_one' (n := P), Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    ext l
    have hl1 : l.1 + 1 < L + 1 := by omega
    have hl0 : l.1 < L + 1 := by omega
    have hR0 : ∀ (t : ℕ) (ht : t < L + 1),
        parentAvg P r ((fineShift (P * r) ^ t) dVec) = 0 := by
      intro t ht
      ext J
      have hJ := congrArg (fun w : EuclideanSpace ℝ (Fin ((L + 1) * P)) ↦
        w.ofLp (finProdFinEquiv (⟨t, ht⟩, J))) hd_shift
      simpa [shiftObsMap_apply] using hJ
    have hdiff0 : (diffBlock P r l.1 dVec).ofLp K = 0 := by
      change ((r : ℝ) • (parentAvg P r ((fineShift (P * r) ^ (l.1 + 1)) dVec) -
        parentAvg P r ((fineShift (P * r) ^ l.1) dVec))).ofLp K = 0
      rw [hR0 (l.1 + 1) hl1, hR0 l.1 hl0, sub_self, smul_zero, PiLp.zero_apply]
    rw [diffBlock_apply P r (by omega) dVec K, hd_eq, parentLift_apply] at hdiff0
    simp only [hK_ne, ↓reduceIte] at hdiff0
    rw [parentLift_apply] at hdiff0
    simp only [↓reduceIte, hpert_at_collar (ξ₁ - ξ₂) l, zero_sub, neg_eq_zero,
      PiLp.sub_apply, sub_eq_zero] at hdiff0
    exact hdiff0
  exact ChartedSpace.not_injOn_of_continuousOn_of_lt hmk hB_open hB_ne hf_cont hf_inj

/-- Product-local continuous encoder lower bound:
for any decoder $G$ reconstructing $\mathcal{O}_L x$ from
$(R x, M_0(x_0), \dots, M_{P-1}(x_{P-1}))$ on the product open set
$\{x \mid \forall K, x_K \in \Omega_K\}$, every local dimension satisfies
$\min\{L, r - 1\} \le m_K$ (valid for all $r \ge 1$ and $\lambda > 0$). -/
theorem productLocal_encoder_lower_bound (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hlam₀ : 0 < lam)
    (Ω_K : Fin P → Set (EuclideanSpace ℝ (Fin r)))
    (hΩ_K : ∀ K : Fin P, IsOpen (Ω_K K) ∧ (Ω_K K).Nonempty)
    (m : Fin P → ℕ)
    (M_K : ∀ K : Fin P, EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin (m K)))
    (hM_cont : ∀ K : Fin P, ContinuousOn (M_K K) (Ω_K K))
    (G : EuclideanSpace ℝ (Fin P) × (∀ K : Fin P, EuclideanSpace ℝ (Fin (m K))) →
      EuclideanSpace ℝ (Fin ((L + 1) * P)))
    (hG : ∀ x ∈ {x : EuclideanSpace ℝ (Fin (P * r)) | ∀ K, parentSlice P r K x ∈ Ω_K K},
      obsMap P r L lam x = G (parentAvg P r x, fun K ↦ M_K K (parentSlice P r K x))) :
    ∀ K : Fin P, min L (r - 1) ≤ m K :=
  productLocal_encoder_lower_bound_of_factor P r L lam hP hlam₀ Ω_K hΩ_K m M_K
    hM_cont fun x y hx hy hR hM ↦ by
      rw [hG x hx, hG y hy]
      exact congrArg G (Prod.ext hR (funext hM))

private noncomputable def queueExtract (P q : ℕ) (t : Fin q) :
    EuclideanSpace ℝ (Fin (q * (P - 1))) →ₗ[ℝ] EuclideanSpace ℝ (Fin (P - 1)) where
  toFun w := WithLp.toLp 2 fun K : Fin (P - 1) ↦ w.ofLp (finProdFinEquiv (t, K))
  map_add' _ _ := by ext K; simp
  map_smul' _ _ := by ext K; simp

private noncomputable def histLin (P r q : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin (q * (P - 1))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin P)
  | 0 => LinearMap.fst ℝ _ _
  | t + 1 =>
    if ht : t < q then
      histLin P r q lam t -
        (r : ℝ)⁻¹ • (anchorLift P ∘ₗ queueExtract P q ⟨t, ht⟩ ∘ₗ LinearMap.snd ℝ _ _)
    else if r ≤ t + 1 then
      let n := t + 1 - r
      lam ^ r • (parentShift P ∘ₗ histLin P r q lam n) -
        ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) •
          histLin P r q lam (n + j.1)
    else 0
termination_by t => t
decreasing_by
  · omega
  · have := NeZero.pos r; omega
  · have := j.isLt; omega

private lemma histLin_apply_eq (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    ∀ t ≤ L, histLin P r (min L (r - 1)) lam t
      (parentAvg P r x, anchoredQueue P r (min L (r - 1)) lam x) =
        parentAvg P r ((upwindOp (P * r) lam ^ t) x) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro htL
    cases t with
    | zero =>
      simp [histLin, pow_zero]
    | succ s =>
      rw [histLin]
      by_cases hs : s < min L (r - 1)
      · simp only [hs, ↓reduceDIte, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.snd_apply]
        have hih := ih s (Nat.lt_succ_self s) (by omega)
        have hq : queueExtract P (min L (r - 1)) ⟨s, hs⟩
            (anchoredQueue P r (min L (r - 1)) lam x) =
            anchorDrop P (periodicDiff P (outflowFlux P r lam s x)) := by
          ext K
          change (anchoredQueue P r (min L (r - 1)) lam x).ofLp
            (finProdFinEquiv (⟨s, hs⟩, K)) = _
          rw [anchoredQueue_apply]
        rw [hih, hq, anchorLift_anchorDrop_of_sum_eq_zero (sum_periodicDiff _),
          ← parentAvg_upwindOp_succ]
      · have hr_le : r ≤ s + 1 := by omega
        simp only [hs, ↓reduceDIte, hr_le, ↓reduceIte, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, LinearMap.sum_apply]
        let n := s + 1 - r
        have hnr : n + r = s + 1 := Nat.sub_add_cancel hr_le
        have hr_pos : 0 < r := NeZero.pos r
        have hn_eq : histLin P r (min L (r - 1)) lam n
            (parentAvg P r x, anchoredQueue P r (min L (r - 1)) lam x) =
            parentAvg P r ((upwindOp (P * r) lam ^ n) x) :=
          ih n (by omega) (by omega)
        have hj_eq : ∀ j : Fin r,
            histLin P r (min L (r - 1)) lam (n + j.1)
              (parentAvg P r x, anchoredQueue P r (min L (r - 1)) lam x) =
              parentAvg P r ((upwindOp (P * r) lam ^ (n + j.1)) x) := fun j ↦
          ih (n + j.1) (by have := j.isLt; omega) (by have := j.isLt; omega)
        rw [hn_eq]
        have hsum_eq : ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) •
            histLin P r (min L (r - 1)) lam (n + j.1)
              (parentAvg P r x, anchoredQueue P r (min L (r - 1)) lam x) =
            ∑ j : Fin r, ((Nat.choose r j.1 : ℝ) * (-(1 - lam)) ^ (r - j.1)) •
              parentAvg P r ((upwindOp (P * r) lam ^ (n + j.1)) x) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hj_eq j]
        rw [hsum_eq, ← saturated_parentAvg_recurrence P r lam n x, hnr]

/-- Attainment of the centralized lower bound:
there exists a linear decoder $G$ reconstructing $\mathcal{O}_L x$ from
$(R x, \mathrm{anchoredQueue}(x))$ for all $x \in \mathbb{R}^{Pr}$
(valid for all $P, r \ge 1$ and $\lambda \in \mathbb{R}$). -/
theorem anchoredQueue_attains (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    ∃ G : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin (min L (r - 1) * (P - 1))) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin ((L + 1) * P)),
      ∀ x : EuclideanSpace ℝ (Fin (P * r)),
        obsMap P r L lam x = G (parentAvg P r x, anchoredQueue P r (min L (r - 1)) lam x) := by
  let q := min L (r - 1)
  refine ⟨{
    toFun := fun p ↦ WithLp.toLp 2 fun row : Fin ((L + 1) * P) ↦
      let b := finProdFinEquiv.symm row
      (histLin P r q lam b.1.1 p).ofLp b.2
    map_add' := fun p₁ p₂ ↦ by ext row; simp
    map_smul' := fun c p ↦ by ext row; simp }, fun x ↦ ?_⟩
  ext row
  rcases finProdFinEquiv.surjective row with ⟨⟨t, K⟩, rfl⟩
  rw [obsMap_apply]
  change _ = (histLin P r q lam (finProdFinEquiv.symm (finProdFinEquiv (t, K))).1.1
    (parentAvg P r x, anchoredQueue P r q lam x)).ofLp
      (finProdFinEquiv.symm (finProdFinEquiv (t, K))).2
  rw [Equiv.symm_apply_apply, histLin_apply_eq P r L lam x t.1 (Nat.lt_succ_iff.mp t.isLt)]

/-- Attainment of the product-local lower bound by the raw local outflow queues: there exists a
linear decoder $G$ reconstructing $\mathcal{O}_L x$ from
$(R x, \mathrm{rawLocalQueue}(x_0), \dots, \mathrm{rawLocalQueue}(x_{P-1}))$ for all
$x \in \mathbb{R}^{Pr}$ (valid for all $P, r \ge 1$ and $\lambda \in \mathbb{R}$). -/
theorem rawLocalQueue_attains (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ) :
    ∃ G : EuclideanSpace ℝ (Fin P) × (Fin P → EuclideanSpace ℝ (Fin (min L (r - 1)))) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin ((L + 1) * P)),
      ∀ x : EuclideanSpace ℝ (Fin (P * r)),
        obsMap P r L lam x =
          G (parentAvg P r x,
            fun K ↦ rawLocalQueue r (min L (r - 1)) lam (parentSlice P r K x)) := by
  let q := min L (r - 1)
  obtain ⟨Gcen, hGcen⟩ := anchoredQueue_attains P r L lam
  let toFlux : (Fin P → EuclideanSpace ℝ (Fin q)) →ₗ[ℝ]
      (Fin q → EuclideanSpace ℝ (Fin P)) :=
    { toFun := fun v t ↦ WithLp.toLp 2 fun K : Fin P ↦ (v K).ofLp t
      map_add' := fun _ _ ↦ by ext t K; simp
      map_smul' := fun _ _ ↦ by ext t K; simp }
  let toAnchored : (Fin P → EuclideanSpace ℝ (Fin q)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (q * (P - 1))) :=
    { toFun := fun v ↦ WithLp.toLp 2 fun idx : Fin (q * (P - 1)) ↦
        let p := finProdFinEquiv.symm idx
        (anchorDrop P (periodicDiff P (toFlux v p.1))).ofLp p.2
      map_add' := fun v₁ v₂ ↦ by ext idx; simp
      map_smul' := fun c v ↦ by ext idx; simp }
  refine ⟨Gcen ∘ₗ LinearMap.prodMap LinearMap.id toAnchored, fun x ↦ ?_⟩
  rw [hGcen x, LinearMap.comp_apply, LinearMap.prodMap_apply, LinearMap.id_apply]
  refine congrArg Gcen (Prod.ext rfl ?_)
  ext idx
  rcases finProdFinEquiv.surjective idx with ⟨⟨t, K⟩, rfl⟩
  rw [anchoredQueue_apply]
  change (anchorDrop P (periodicDiff P (outflowFlux P r lam t.1 x))).ofLp K =
    (anchorDrop P (periodicDiff P (toFlux
      (fun J ↦ rawLocalQueue r q lam (parentSlice P r J x))
      (finProdFinEquiv.symm (finProdFinEquiv (t, K))).1))).ofLp
        (finProdFinEquiv.symm (finProdFinEquiv (t, K))).2
  rw [Equiv.symm_apply_apply]
  have hflux : toFlux (fun J ↦ rawLocalQueue r q lam (parentSlice P r J x)) t =
      outflowFlux P r lam t.1 x := by
    ext J
    exact (outflow_eq_rawLocalQueue P r q lam ((min_le_right L (r - 1)).trans (Nat.sub_le r 1))
      x J t).symm
  rw [hflux]

/-- Exact centralized finite-horizon excess memory dimension on any nonempty open set $\Omega$:
$d_L^{\mathrm{cen}}(\Omega) = (P - 1)\min\{L, r - 1\}$ (valid for all $\lambda > 0$). -/
theorem excessMemoryDim_eq (P r L : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (hP : 2 ≤ P) (hr : 2 ≤ r) (hlam₀ : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin (P * r)))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    excessMemoryDim P r L lam Ω = (P - 1) * min L (r - 1) := by
  let q := min L (r - 1)
  have hdim : q * (P - 1) = (P - 1) * q := mul_comm q (P - 1)
  obtain ⟨G, hG⟩ := anchoredQueue_attains P r L lam
  let swapM : EuclideanSpace ℝ (Fin (q * (P - 1))) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin ((P - 1) * q)) :=
    { toFun := fun w ↦ WithLp.toLp 2 fun i ↦ w.ofLp (Fin.cast hdim.symm i)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  let swapG : EuclideanSpace ℝ (Fin ((P - 1) * q)) → EuclideanSpace ℝ (Fin (q * (P - 1))) :=
    fun w ↦ WithLp.toLp 2 fun i ↦ w.ofLp (Fin.cast hdim i)
  let M : EuclideanSpace ℝ (Fin (P * r)) → EuclideanSpace ℝ (Fin ((P - 1) * q)) :=
    swapM ∘ₗ anchoredQueue P r q lam
  let G' : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin ((P - 1) * q)) →
      EuclideanSpace ℝ (Fin ((L + 1) * P)) := fun p ↦ G (p.1, swapG p.2)
  have hM_cont : ContinuousOn M Ω :=
    (LinearMap.continuous_of_finiteDimensional (swapM ∘ₗ anchoredQueue P r q lam)).continuousOn
  have hG'_eq : ∀ x ∈ Ω, obsMap P r L lam x = G' (parentAvg P r x, M x) := by
    intro x _
    have hsw : swapG (M x) = anchoredQueue P r q lam x := by
      ext i
      simp [swapG, M, swapM]
    change obsMap P r L lam x = G (parentAvg P r x, swapG (M x))
    rw [hsw]
    exact hG x
  have hmem : (P - 1) * q ∈
      {d : ℕ | ∃ (M : EuclideanSpace ℝ (Fin (P * r)) → EuclideanSpace ℝ (Fin d))
        (G : EuclideanSpace ℝ (Fin P) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin ((L + 1) * P))),
        ContinuousOn M Ω ∧ ∀ x ∈ Ω, obsMap P r L lam x = G (parentAvg P r x, M x)} :=
    ⟨M, G', hM_cont, hG'_eq⟩
  rw [excessMemoryDim_def]
  refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨(P - 1) * q, hmem⟩ ?_)
  rintro d ⟨Md, Gd, hMd, hGd⟩
  exact centralized_encoder_lower_bound P r L lam hP hr hlam₀ hΩ_open hΩ_ne Md hMd Gd hGd

end RankAndAttainment

end Papers.arxiv_2608_08633
