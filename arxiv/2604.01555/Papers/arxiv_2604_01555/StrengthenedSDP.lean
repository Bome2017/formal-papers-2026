module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01555.GroundStateSDP
public import Papers.arxiv_2604_01555.HeisenbergModels
public import Papers.arxiv_2604_01555.HeisenbergSymmetries
public import Papers.arxiv_2604_01555.ReducedDensityBlocks
public import Papers.arxiv_2604_01555.LatticePermSymmetries
public import PaperLib.Algebra.Star.HermitianSquares

/-!
# Strengthened SDP Relaxations, State Optimality, Observables, and `N = 2` Witness

Formalizes Sections 5.1–5.2, Section 6 observables, and a concrete `N = 2` singlet joint
non-vacuity witness for Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under
standard Lean axioms.
-/

public section
namespace Papers.arxiv_2604_01555
open Complex Matrix
open scoped ComplexOrder MatrixOrder

/-! ### 1. `U(1)` Invariance, Averaging, and RDM Half-Sector Strengthening (§5.1) -/
section RDMStrengthening

/-- Embedding `embedPauliAlg hk` commutes with `U(1)` rotation `zRotAut θ`. -/
theorem zRotAut_embedPauliAlg {k N : ℕ} (hk : k ≤ N) (θ : ℝ) (x : PauliAlgebra k) :
    zRotAut θ (embedPauliAlg hk x) = embedPauliAlg hk (zRotAut θ x) :=
  DFunLike.congr_fun (pauliAlgebra_hom_ext (f := (zRotAut (N := N) θ).toStarAlgHom.comp
    (embedPauliAlg hk)) (g := (embedPauliAlg hk).comp (zRotAut (N := k) θ).toStarAlgHom)
    fun _ a ↦ by cases a <;> simp) x

private noncomputable def ladderGen {k : ℕ} (i : Fin k) : Fin 4 → PauliAlgebra k
  | 0 => 1 | 1 => sigma i .z
  | 2 => sigma i .x + I • sigma i .y | 3 => sigma i .x - I • sigma i .y
private def ladderWeight : Fin 4 → ℤ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => -1
private noncomputable def ladderMonomial {k : ℕ} (w : Fin k → Fin 4) : PauliAlgebra k :=
  ((List.finRange k).map fun i ↦ ladderGen i (w i)).prod
private def ladderNetWeight {k : ℕ} (w : Fin k → Fin 4) : ℤ := ∑ i : Fin k, ladderWeight (w i)

private lemma zRotAut_ladderGen {k : ℕ} (θ : ℝ) (i : Fin k) (c : Fin 4) : zRotAut θ
    (ladderGen i c) = exp ((ladderWeight c : ℂ) * (θ : ℂ) * I) • ladderGen i c := by
  fin_cases c <;> try (simp [ladderGen, ladderWeight]; done)
  · simp only [ladderGen, ladderWeight, Int.cast_one, one_mul, map_add, map_smul, zRotAut_sigma_x,
      zRotAut_sigma_y, exp_mul_I, ← ofReal_cos, ← ofReal_sin, smul_add, add_smul, smul_smul]
    rw [add_mul, mul_assoc _ I I, I_mul_I]; module
  · rw [show (ladderWeight _ : ℂ) * (θ : ℂ) * I = (-θ : ℂ) * I by simp [ladderWeight], exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, ← ofReal_cos, ← ofReal_sin]; simp only [ladderGen,
      map_sub, map_smul, zRotAut_sigma_x, zRotAut_sigma_y, smul_add, smul_sub, smul_smul]
    rw [add_mul, mul_assoc _ I I, I_mul_I]; module
private lemma list_prod_smul {k : ℕ} (L : List (Fin k)) (g : Fin k → ℂ)
    (f : Fin k → PauliAlgebra k) : (L.map fun i ↦ g i • f i).prod =
      (L.map g).prod • (L.map f).prod := by induction L with
  | nil => simp | cons _ _ ih => rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]; rfl
private lemma zRotAut_ladderMonomial {k : ℕ} (θ : ℝ) (w : Fin k → Fin 4) : zRotAut θ
    (ladderMonomial w) = exp ((ladderNetWeight w : ℂ) * (θ : ℂ) * I) • ladderMonomial w := by
  have hexp (L : List (Fin k)) : (L.map fun i ↦ exp ((ladderWeight (w i) : ℂ) * (θ : ℂ) *
      I)).prod = exp (((L.map fun i ↦ ladderWeight (w i)).sum : ℂ) * (θ : ℂ) * I) := by
    induction L with | nil => simp | cons _ _ ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, Int.cast_add, ih, ← exp_add]
      congr 1; ring
  rw [ladderMonomial, map_list_prod, List.map_map, show (List.finRange k).map (⇑(zRotAut θ) ∘
    fun i ↦ ladderGen i (w i)) = _ from List.map_congr_left fun i _ ↦
    zRotAut_ladderGen θ i (w i), list_prod_smul, hexp, ← Fin.sum_univ_def]; rfl
private lemma commutator_totalZ_ladderMonomial {k : ℕ} (w : Fin k → Fin 4) :
    (∑ i : Fin k, sigma i .z) * ladderMonomial w - ladderMonomial w * (∑ i : Fin k, sigma i .z) =
      (2 * (ladderNetWeight w : ℂ)) • ladderMonomial w := by
  let Z : PauliAlgebra k := ∑ i : Fin k, sigma i .z
  have hgen (i : Fin k) (c : Fin 4) :
      Z * ladderGen i c - ladderGen i c * Z = (2 * (ladderWeight c : ℂ)) • ladderGen i c := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _
      hj ↦ by have h (a) := sigma_mul_comm_of_ne hj .z a; fin_cases c <;> simp [ladderGen, mul_add,
      add_mul, mul_sub, sub_mul, h .x, h .y, h .z]) (by simp)]
    fin_cases c <;> simp only [ladderGen, ladderWeight, Int.cast_one, Int.cast_neg, mul_one,
      mul_neg, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, sigma_z_mul_x,
      sigma_z_mul_y, sigma_x_mul_z, sigma_y_mul_z, smul_smul] <;>
      first | (simp; done) | (rw [I_mul_I]; module)
  have hlist (L : List (Fin k)) : Z * (L.map fun i ↦ ladderGen i (w i)).prod -
      (L.map fun i ↦ ladderGen i (w i)).prod * Z = (2 * ((L.map fun i ↦
        ladderWeight (w i)).sum : ℂ)) • (L.map fun i ↦ ladderGen i (w i)).prod := by
    induction L with | nil => simp | cons i t ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, Int.cast_add,
        show Z * (ladderGen i (w i) * _) - ladderGen i (w i) * _ * Z = (Z * ladderGen i (w i) -
          ladderGen i (w i) * Z) * _ + ladderGen i (w i) * (Z * _ - _ * Z) from by noncomm_ring,
        hgen, ih, smul_mul_assoc, mul_smul_comm, ← add_smul]; congr 1; ring
  simpa [ladderMonomial, ladderNetWeight, ← Fin.sum_univ_def] using hlist (List.finRange k)
private lemma list_prod_mem_span_ladderGen {k : ℕ} (L : List (Fin k)) (hL : L.Nodup)
    (f : Fin k → PauliAlgebra k) (hf : ∀ i ∈ L, f i ∈ Submodule.span ℂ (Set.range (ladderGen i))) :
    (L.map f).prod ∈ Submodule.span ℂ
      { x | ∃ w : Fin k → Fin 4, (L.map fun i ↦ ladderGen i (w i)).prod = x } := by
  induction L with | nil => exact Submodule.subset_span ⟨fun _ ↦ 0, rfl⟩ | cons j t ih =>
    rw [List.nodup_cons] at hL; rw [List.map_cons, List.prod_cons]
    refine Submodule.span_induction (fun _ ⟨c, hc⟩ ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by
      rw [add_mul]; exact Submodule.add_mem _ ha hb) (fun _ _ _ ha ↦ by
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha) (hf j (by simp))
    subst hc; refine Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ ?_) (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [mul_add]; exact Submodule.add_mem _ ha hb)
      (fun _ _ _ hb ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hb)
      (ih hL.2 fun i hi ↦ hf i (by simp [hi]))
    subst hw; refine Submodule.subset_span ⟨fun i ↦ if i = j then c else w i, ?_⟩
    simp only [List.map_cons, List.prod_cons, ↓reduceIte]; congr 2
    exact List.map_congr_left fun r hr ↦ by simp [show r ≠ j from fun h ↦ hL.1 (h ▸ hr)]
private lemma mem_span_ladderMonomial {k : ℕ} (x : PauliAlgebra k) :
    x ∈ Submodule.span ℂ (Set.range (ladderMonomial (k := k))) := by
  have hs {i : Fin k} (c : Fin 4) :
      ladderGen i c ∈ Submodule.span ℂ (Set.range (ladderGen i)) := Submodule.subset_span ⟨c, rfl⟩
  have hgen (i : Fin k) (u : Option PauliAxis) :
      sigmaOption i u ∈ Submodule.span ℂ (Set.range (ladderGen i)) := by
    rcases u with _ | (_ | _ | _)
    · simpa [ladderGen] using hs 0
    · rw [sigmaOption_some, show sigma i .x =
        (1 / 2 : ℂ) • ladderGen i 2 + (1 / 2 : ℂ) • ladderGen i 3 by simp [ladderGen]; module]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hs 2)) (Submodule.smul_mem _ _ (hs 3))
    · rw [sigmaOption_some, show sigma i .y = (-I / 2 : ℂ) • ladderGen i 2 + (I / 2 : ℂ) •
        ladderGen i 3 by simp only [ladderGen, smul_add, smul_sub, smul_smul, neg_div, neg_mul,
          show (I / 2 : ℂ) * I = -(1 / 2 : ℂ) by rw [div_mul_eq_mul_div, I_mul_I]; ring]; module]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hs 2)) (Submodule.smul_mem _ _ (hs 3))
    · simpa [ladderGen] using hs 1
  rw [eq_sum_pauliCoeff x]; refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
  simpa [Set.range, ladderMonomial, ← pauliMonomial_def] using list_prod_mem_span_ladderGen
    (List.finRange k) (List.nodup_finRange k) (fun i ↦ sigmaOption i (q i)) fun i _ ↦ hgen i (q i)

/-- Finite-order `U(1)` group averaging `ℓ̄(x) = (N + 1)⁻¹ ∑_{j=0}^N ℓ(R_z(2πj/(N+1)) x)`. -/
noncomputable def zRotAvg (N : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : PauliAlgebra N →ₗ[ℂ] ℂ :=
  ((N + 1 : ℂ)⁻¹) • ∑ j : Fin (N + 1), ℓ.comp (zRotAut (2 * Real.pi * (j.1 : ℝ) /
    ((N + 1 : ℕ) : ℝ))).toStarAlgHom.toAlgHom.toLinearMap
theorem zRotAvg_def (N : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : zRotAvg N ℓ = ((N + 1 : ℂ)⁻¹) •
    ∑ j : Fin (N + 1), ℓ.comp (zRotAut (2 * Real.pi * (j.1 : ℝ) /
      ((N + 1 : ℕ) : ℝ))).toStarAlgHom.toAlgHom.toLinearMap := (rfl)
@[simp, grind =] theorem zRotAvg_apply (N : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (x : PauliAlgebra N) : zRotAvg N ℓ x = ((N + 1 : ℂ)⁻¹) * ∑ j : Fin (N + 1),
      ℓ (zRotAut (2 * Real.pi * (j.1 : ℝ) / ((N + 1 : ℕ) : ℝ)) x) := by simp [zRotAvg_def]

private lemma zRotAvg_ladderMonomial {N : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (w : Fin N → Fin 4) :
    zRotAvg N ℓ (ladderMonomial w) =
      if ladderNetWeight w = 0 then ℓ (ladderMonomial w) else 0 := by
  rw [zRotAvg_apply]; simp_rw [zRotAut_ladderMonomial, map_smul, smul_eq_mul, ← Finset.sum_mul]
  set m : ℤ := ladderNetWeight w; have hN1 : (N + 1 : ℂ) ≠ 0 := by positivity
  let ζ : ℂ := exp ((2 * (Real.pi : ℂ) * (m : ℂ) / ((N + 1 : ℕ) : ℂ)) * I)
  rw [show (∑ j : Fin (N + 1), exp ((m : ℂ) * ((2 * Real.pi * (j.1 : ℝ) / ((N + 1 : ℕ) : ℝ) : ℝ)
      : ℂ) * I)) = ∑ j ∈ Finset.range (N + 1), ζ ^ j by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← exp_nat_mul]; congr 1; push_cast; ring]
  by_cases hm : m = 0
  · simp [hm, ζ, ← mul_assoc, inv_mul_cancel₀ hN1]
  · have hζ_pow : ζ ^ (N + 1) = 1 := by
      dsimp only [ζ]; rw [← exp_nat_mul, show ((N + 1 : ℕ) : ℂ) * ((2 * (Real.pi : ℂ) * (m : ℂ) /
        ((N + 1 : ℕ) : ℂ)) * I) = (m : ℂ) * (2 * (Real.pi : ℂ) * I) by field_simp [hN1],
        exp_int_mul, exp_two_pi_mul_I, _root_.one_zpow]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨n, hn⟩ := exp_eq_one_iff.mp h1
      have hint : m = n * ((N + 1 : ℕ) : ℤ) := Int.cast_injective (α := ℂ) (by
        rw [Int.cast_mul, Int.cast_natCast, ← div_eq_iff (by exact_mod_cast hN1)]
        exact mul_right_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero] :
          (2 * (Real.pi : ℂ) * I) ≠ 0) (by linear_combination hn))
      have hbd : |m| ≤ (N : ℤ) := (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum
        (g := fun _ ↦ (1 : ℤ)) fun i _ ↦ by
          generalize hc : w i = c; fin_cases c <;> simp [ladderWeight]).trans (by simp)
      push_cast at hint
      rcases lt_trichotomy n 0 with hn | rfl | hn <;> [nlinarith [abs_le.mp hbd];
        exact hm (by simp [hint]); nlinarith [abs_le.mp hbd]]
    have hgeom := geom_sum_mul ζ (N + 1); rw [hζ_pow, sub_self] at hgeom
    simp [hm, (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)]

/-- `zRotAvg N ℓ` is `U(1)`-invariant for every angle `θ : ℝ`. -/
theorem zRotAvg_comp_zRotAut (N : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (θ : ℝ) (x : PauliAlgebra N) :
    zRotAvg N ℓ (zRotAut θ x) = zRotAvg N ℓ x := by
  refine Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by
    simp [map_add, ha, hb]) (fun _ _ _ ha ↦ by simp [map_smul, ha]) (mem_span_ladderMonomial x)
  subst hw; rw [zRotAut_ladderMonomial, map_smul, zRotAvg_ladderMonomial]; split_ifs <;> simp_all
/-- `zRotAvg N ℓ` agrees with `ℓ` on every `U(1)`-fixed element `x`. -/
theorem zRotAvg_eq_of_fixed (N : ℕ) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {x : PauliAlgebra N}
    (hx : ∀ θ : ℝ, zRotAut θ x = x) : zRotAvg N ℓ x = ℓ x := by
  rw [zRotAvg_apply]; simp [hx, ← mul_assoc, inv_mul_cancel₀ (by positivity : (N + 1 : ℂ) ≠ 0)]
/-- `zRotAvg` preserves `StarAlgebra.IsState`. -/
theorem isState_zRotAvg {N : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) :
    StarAlgebra.IsState (zRotAvg N ℓ) := by
  refine (StarAlgebra.isState_iff_forall_isSumOfHermitianSquares_nonneg _).mpr
    ⟨(zRotAvg_eq_of_fixed N ℓ fun θ ↦ map_one (zRotAut θ)).trans hℓ.map_one, fun a ha ↦ ?_⟩
  rw [zRotAvg_apply, ← ofReal_natCast, ← ofReal_one, ← ofReal_add, ← ofReal_inv]
  exact mul_nonneg (zero_le_real.mpr (by positivity)) (Finset.sum_nonneg fun j _ ↦
    hℓ.apply_nonneg_of_isSumOfHermitianSquares (ha.map (zRotAut _).toStarAlgHom))

/-- **`U(1)` invariance implies vanishing subsystem `z`-commutator (§5.1, L798).** -/
theorem u1Invariant_commutator_totalMagZ_eq_zero {N k : ℕ} (hk : k ≤ N)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hU1 : ∀ (θ : ℝ) (x : PauliAlgebra N), ℓ (zRotAut θ x) = ℓ x)
    (q : PauliString k) : ℓ (embedPauliAlg hk ((∑ i : Fin k, sigma i .z) * pauliMonomial q -
      pauliMonomial q * (∑ i : Fin k, sigma i .z))) = 0 := by
  let ℓk : PauliAlgebra k →ₗ[ℂ] ℂ := ℓ.comp (embedPauliAlg hk).toAlgHom.toLinearMap
  have havg (y : PauliAlgebra k) : zRotAvg k ℓk y = ℓk y := by
    rw [zRotAvg_apply]; simp [show ∀ θ : ℝ, ℓk (zRotAut θ y) = ℓk y from fun θ ↦ by
      change ℓ (embedPauliAlg hk (zRotAut θ y)) = ℓ (embedPauliAlg hk y)
      rw [← zRotAut_embedPauliAlg hk, hU1], ← mul_assoc,
      inv_mul_cancel₀ (by positivity : (k + 1 : ℂ) ≠ 0)]
  change ℓk ((∑ i : Fin k, sigma i .z) * pauliMonomial q -
    pauliMonomial q * (∑ i : Fin k, sigma i .z)) = 0
  refine Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [mul_add, add_mul, add_sub_add_comm, map_add, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul, smul_eq_mul, ha,
      mul_zero]) (mem_span_ladderMonomial (pauliMonomial q))
  subst hw; rw [commutator_totalZ_ladderMonomial, map_smul, smul_eq_mul]
  by_cases hm : ladderNetWeight w = 0 <;>
    [simp [hm]; (rw [← havg (ladderMonomial w), zRotAvg_ladderMonomial]; simp [hm])]
/-- Any `U(1)`-invariant `ℓ` yields `rdmPosMatrix k hk ℓ` commuting with `totalMagZ k`. -/
theorem commute_rdmPosMatrix_totalMagZ_of_u1Invariant {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (hU1 : ∀ (θ : ℝ) (x : PauliAlgebra N), ℓ (zRotAut θ x) = ℓ x) :
    Commute (rdmPosMatrix k hk ℓ) (totalMagZ k) :=
  commute_rdmPosMatrix_totalMagZ k hk ℓ (u1Invariant_commutator_totalMagZ_eq_zero hk hU1)
/-- **`U(1)` + `s_{yz}` RDM half-sector equivalence (§5.1, L798).** -/
theorem posSemidef_rdmPosMatrix_iff_half_sectors_of_u1Invariant {N : ℕ} (k : ℕ) (hk : k ≤ N)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (hU1 : ∀ (θ : ℝ) (x : PauliAlgebra N), ℓ (zRotAut θ x) = ℓ x)
    (hsyz : ∀ x : PauliAlgebra N, ℓ (signFlipYZ N x) = ℓ x) : (rdmPosMatrix k hk ℓ).PosSemidef ↔
    ∀ r : Fin (k + 1), 2 * r.1 ≤ k → ((rdmPosMatrix k hk ℓ).submatrix (Subtype.val :
      {σ : SpinConfig k // hammingWeight σ = r} → SpinConfig k) Subtype.val).PosSemidef :=
  posSemidef_rdmPosMatrix_iff_half_sectors k hk ℓ
    (u1Invariant_commutator_totalMagZ_eq_zero hk hU1) (fun _ ↦ hsyz _)

private def swap23 : Fin 4 → Fin 4 | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
private def sgnYZ : Fin 4 → ℂ | 0 => 1 | 1 => -1 | 2 => 1 | 3 => 1
/-- `U(1)`-averaging preserves `s_{yz}`-invariance. -/
theorem zRotAvg_signFlipYZ_eq {N : ℕ} {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hsyz : ∀ x : PauliAlgebra N, ℓ (signFlipYZ N x) = ℓ x) (x : PauliAlgebra N) :
    zRotAvg N ℓ (signFlipYZ N x) = zRotAvg N ℓ x := by
  refine Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by
    simp [map_add, ha, hb]) (fun _ _ _ ha ↦ by simp [map_smul, ha]) (mem_span_ladderMonomial x)
  subst hw; have hgen (i : Fin N) (c : Fin 4) :
      signFlipYZ N (ladderGen i c) = sgnYZ c • ladderGen i (swap23 c) := by
    fin_cases c <;> simp [ladderGen, sgnYZ, swap23, sYZ_def, sub_eq_add_neg]
  have hmon : signFlipYZ N (ladderMonomial w) =
      (((List.finRange N).map fun i ↦ sgnYZ (w i)).prod) • ladderMonomial (swap23 ∘ w) := by
    rw [ladderMonomial, map_list_prod, List.map_map, show (List.finRange N).map (⇑(signFlipYZ N) ∘
      fun i ↦ ladderGen i (w i)) = _ from List.map_congr_left fun i _ ↦ hgen i (w i),
      list_prod_smul]; rfl
  have hwt : ladderNetWeight (swap23 ∘ w) = -ladderNetWeight w := by
    simp only [ladderNetWeight, Function.comp_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      generalize hc : w i = c; fin_cases c <;> simp [swap23, ladderWeight]
  rw [hmon, map_smul, zRotAvg_ladderMonomial, zRotAvg_ladderMonomial]; simp_rw [hwt, neg_eq_zero]
  split_ifs <;> [rw [← map_smul, ← hmon, hsyz]; simp]

/-- Existence of a `U(1)`- and `s_{yz}`-invariant minimizing state yielding `(5.2)`. -/
theorem exists_u1_syz_groundState {N k : ℕ} (hk : k ≤ N) {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) (hU1 : ∀ θ : ℝ, zRotAut θ H = H) (hsyz : signFlipYZ N H = H) :
    ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, StarAlgebra.IsState ℓ ∧ (ℓ H).re = groundStateEnergy H ∧
      (∀ (θ : ℝ) (x : PauliAlgebra N), ℓ (zRotAut θ x) = ℓ x) ∧
      (∀ x : PauliAlgebra N, ℓ (signFlipYZ N x) = ℓ x) ∧ (rdmPosMatrix k hk ℓ).PosSemidef ∧
      Commute (rdmPosMatrix k hk ℓ) (totalMagZ k) ∧
      (∀ r : Fin (k + 1), 2 * r.1 ≤ k → ((rdmPosMatrix k hk ℓ).submatrix (Subtype.val :
        {σ : SpinConfig k // hammingWeight σ = r} → SpinConfig k) Subtype.val).PosSemidef) := by
  obtain ⟨ℓ₀, hℓ₀, hℓ₀eq⟩ := exists_isState_eq_groundStateEnergy hH
  let ℓ₁ : PauliAlgebra N →ₗ[ℂ] ℂ :=
    (1 / 2 : ℂ) • (ℓ₀ + ℓ₀.comp (signFlipYZ N).toStarAlgHom.toAlgHom.toLinearMap)
  have hℓ₁_st : StarAlgebra.IsState ℓ₁ :=
    (StarAlgebra.isState_iff_forall_isSumOfHermitianSquares_nonneg _).mpr
      ⟨by simp [ℓ₁, hℓ₀.map_one]; norm_num, fun a ha ↦ by
        rw [show ℓ₁ a = ((1 / 2 : ℝ) : ℂ) * (ℓ₀ a + ℓ₀ (signFlipYZ N a)) by simp [ℓ₁]; ring]
        exact mul_nonneg (zero_le_real.mpr (by norm_num)) (add_nonneg
          (hℓ₀.apply_nonneg_of_isSumOfHermitianSquares ha)
          (hℓ₀.apply_nonneg_of_isSumOfHermitianSquares (ha.map (signFlipYZ N).toStarAlgHom)))⟩
  have hℓ₁_syz (x : PauliAlgebra N) : ℓ₁ (signFlipYZ N x) = ℓ₁ x := by
    change (1 / 2 : ℂ) * (ℓ₀ (signFlipYZ N x) + ℓ₀ (signFlipYZ N (signFlipYZ N x))) = _
    rw [show signFlipYZ N (signFlipYZ N x) = x from DFunLike.congr_fun (pauliAlgebra_hom_ext
      (f := (signFlipYZ N).toStarAlgHom.comp (signFlipYZ N).toStarAlgHom)
      (g := StarAlgHom.id ℂ _) fun _ a ↦ by cases a <;> simp [sYZ_def]) x, add_comm]; rfl
  let ℓ := zRotAvg N ℓ₁; have hℓ_st := isState_zRotAvg hℓ₁_st
  have hpsd := posSemidef_rdmPosMatrix_of_isState k hk hℓ_st
  have hU := zRotAvg_comp_zRotAut N ℓ₁; have hS := zRotAvg_signFlipYZ_eq hℓ₁_syz
  refine ⟨ℓ, hℓ_st, ?_, hU, hS, hpsd, commute_rdmPosMatrix_totalMagZ_of_u1Invariant k hk ℓ hU,
    (posSemidef_rdmPosMatrix_iff_half_sectors_of_u1Invariant k hk ℓ hU hS).mp hpsd⟩
  rw [zRotAvg_eq_of_fixed N ℓ₁ hU1]
  change ((1 / 2 : ℂ) * (ℓ₀ H + ℓ₀ (signFlipYZ N H))).re = groundStateEnergy H
  rw [hsyz, show (1 / 2 : ℂ) * (ℓ₀ H + ℓ₀ H) = ℓ₀ H by ring, hℓ₀eq]

private lemma bddBelow_isMomentFeasible_energy {N d : ℕ} {H : PauliAlgebra N}
    (hdeg : pauliDeg H ≤ 2 * d) : BddBelow
      { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧ (ℓ H).re = r } := by
  classical
  have hsplit (p : BoundedPauliString N (2 * d)) : ∃ v w : BoundedPauliString N d,
      pauliMonomial v.1 * pauliMonomial w.1 = pauliMonomial p.1 := by
    obtain ⟨s₁, hs₁, hcard⟩ :=
      Finset.exists_subset_card_eq (min_le_right d (pauliStringSupport p.1).card)
    have hv : pauliStringDeg (fun i ↦ if i ∈ s₁ then p.1 i else none) ≤ d :=
      (pauliStringDeg_def _ ▸ Finset.card_le_card (t := s₁) fun i hi ↦ by
        by_contra h; simp [mem_pauliStringSupport, h] at hi).trans (hcard ▸ min_le_left _ _)
    have hw : pauliStringDeg (fun i ↦ if i ∈ s₁ then none else p.1 i) ≤ d :=
      (pauliStringDeg_def _ ▸ Finset.card_le_card (t := pauliStringSupport p.1 \ s₁) fun i hi ↦
        Finset.mem_sdiff.mpr (by rw [mem_pauliStringSupport] at hi; by_cases h : i ∈ s₁ <;>
          simp_all [mem_pauliStringSupport])).trans
        (by have := p.2; rw [Finset.card_sdiff_of_subset hs₁, hcard, ← pauliStringDeg_def]; omega)
    refine ⟨⟨_, hv⟩, ⟨_, hw⟩, (pauliRep_bijective N).1 ?_⟩
    simp only [map_mul, pauliRep_pauliMonomial, tensorDiagMatrix_mul]
    congr 1; ext1 i; by_cases hi : i ∈ s₁ <;> simp [hi, pauliOptionMatrix_none]
  have hnorm {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : IsMomentFeasible N d ℓ)
      (v w : BoundedPauliString N d) : ‖pauliMomentMatrix d ℓ v w‖ ≤ 1 := by
    obtain ⟨hM, _, h1⟩ := isMomentFeasible_iff.mp hℓ
    have hdet := (Complex.le_def.mp (hM.submatrix ![v, w]).det_nonneg).1
    simp only [det_fin_two, submatrix_apply, cons_val_zero, cons_val_one, show ∀ u,
      pauliMomentMatrix d ℓ u u = 1 from fun u ↦ by simp [pauliMomentMatrix_apply, h1], one_mul,
      (hM.isHermitian.apply w v).symm, Complex.sub_re, Complex.one_re, Complex.zero_re, show
      (pauliMomentMatrix d ℓ v w * star (pauliMomentMatrix d ℓ v w)).re =
      ‖pauliMomentMatrix d ℓ v w‖ ^ 2 by rw [Complex.star_def, Complex.mul_conj']; norm_cast]
      at hdet; nlinarith [norm_nonneg (pauliMomentMatrix d ℓ v w)]
  refine ⟨-(∑ u : BoundedPauliString N (2 * d), ‖pauliCoeff u.1 H‖), fun r ⟨ℓ, hℓ, heq⟩ ↦ ?_⟩
  rw [← heq]; refine neg_le_of_abs_le ((abs_re_le_norm (ℓ H)).trans ?_)
  rw [show ℓ H = ∑ u : BoundedPauliString N (2 * d), pauliCoeff u.1 H * ℓ (pauliMonomial u.1) by
    conv_lhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hdeg]; simp [map_sum, map_smul]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
  obtain ⟨v, w, hvw⟩ := hsplit u; rw [norm_mul]
  have hℓu : ‖ℓ (pauliMonomial u.1)‖ ≤ 1 := by
    simpa [pauliMomentMatrix_apply, star_pauliMonomial, hvw] using hnorm hℓ v w
  exact (mul_le_mul_of_nonneg_left hℓu (norm_nonneg _)).trans (mul_one _).le
private lemma moment_relaxation_sound {N d : ℕ} {H : PauliAlgebra N} (hdeg : pauliDeg H ≤ 2 * d)
    {S : Set ℝ} (hsub : ∀ r ∈ S, ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧
      (ℓ H).re = r) (hgs : groundStateEnergy H ∈ S) :
    momentLowerBound H d ≤ sInf S ∧ sInf S ≤ groundStateEnergy H := by
  obtain ⟨b, hb⟩ := bddBelow_isMomentFeasible_energy hdeg
  exact ⟨momentLowerBound_def H d ▸ le_csInf ⟨_, hgs⟩ fun r hr ↦ csInf_le ⟨b, hb⟩ (hsub r hr),
    csInf_le ⟨b, fun r hr ↦ hb (hsub r hr)⟩ hgs⟩

/-- For any `x` of Pauli degree `≤ 2 * d`, `momentFunctionalOfVec` matches `ℓ x`. -/
theorem momentFunctionalOfVec_eq_of_pauliDeg_le {N d : ℕ} (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    {x : PauliAlgebra N} (hx : pauliDeg x ≤ 2 * d) :
    momentFunctionalOfVec (d := d) (fun u ↦ ℓ (pauliMonomial u.1)) x = ℓ x := by
  conv_lhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hx]
  conv_rhs => rw [eq_sum_boundedPauliString_of_pauliDeg_le hx]
  simp only [map_sum, map_smul, momentFunctionalOfVec_pauliMonomial]
/-- When `k ≤ 2 * d`, `rdmPosMatrix k hk ℓ` depends only on the `2d`-moment vector of `ℓ`. -/
theorem rdmPosMatrix_momentFunctionalOfVec_eq {N d k : ℕ} (hk : k ≤ N) (hkd : k ≤ 2 * d)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : rdmPosMatrix k hk (momentFunctionalOfVec (d := d) fun u ↦
      ℓ (pauliMonomial u.1)) = rdmPosMatrix k hk ℓ := by
  rw [rdmPosMatrix_def, rdmPosMatrix_def]; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hdeg : pauliStringDeg (embedPauliString hk q) ≤ 2 * d :=
    (pauliStringDeg_def _ ▸ Finset.card_le_card (t := subsiteFinset hk) fun i hi ↦ by
      rw [mem_pauliStringSupport] at hi; rw [mem_subsiteFinset_iff]; by_contra hnot
      simp [embedPauliString_apply_of_le hk q (not_lt.mp hnot)] at hi).trans
      (subsiteFinset_def hk ▸ Finset.card_image_le.trans (by simp [hkd]))
  rw [momentFunctionalOfVec_pauliMonomial (u := ⟨embedPauliString hk q, hdeg⟩)]

/-- RDM-strengthened `d`-th order moment relaxation `(3.6) + (5.2)`. -/
noncomputable def rdmMomentLowerBound {N : ℕ} (H : PauliAlgebra N) (d k : ℕ) (hk : k ≤ N) : ℝ :=
  sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
    IsMomentFeasible N d ℓ ∧ (rdmPosMatrix k hk ℓ).PosSemidef ∧ (ℓ H).re = r }
theorem rdmMomentLowerBound_def {N : ℕ} (H : PauliAlgebra N) (d k : ℕ) (hk : k ≤ N) :
    rdmMomentLowerBound H d k hk = sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsMomentFeasible N d ℓ ∧ (rdmPosMatrix k hk ℓ).PosSemidef ∧ (ℓ H).re = r } := (rfl)
/-- Half-sector RDM-strengthened `d`-th order moment relaxation (`§5.1`, L798). -/
noncomputable def rdmHalfSectorMomentLowerBound {N : ℕ} (H : PauliAlgebra N) (d k : ℕ)
    (hk : k ≤ N) : ℝ := sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧
  (∀ (θ : ℝ) (x : PauliAlgebra N), ℓ (zRotAut θ x) = ℓ x) ∧ (∀ x, ℓ (signFlipYZ N x) = ℓ x) ∧
  (∀ r : Fin (k + 1), 2 * r.1 ≤ k → ((rdmPosMatrix k hk ℓ).submatrix (Subtype.val :
    {σ : SpinConfig k // hammingWeight σ = r} → SpinConfig k) Subtype.val).PosSemidef) ∧
  (ℓ H).re = r }
theorem rdmHalfSectorMomentLowerBound_def {N : ℕ} (H : PauliAlgebra N) (d k : ℕ) (hk : k ≤ N) :
    rdmHalfSectorMomentLowerBound H d k hk = sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
      IsMomentFeasible N d ℓ ∧ (∀ (θ : ℝ) (x : PauliAlgebra N), ℓ (zRotAut θ x) = ℓ x) ∧
      (∀ x, ℓ (signFlipYZ N x) = ℓ x) ∧ (∀ r : Fin (k + 1), 2 * r.1 ≤ k →
        ((rdmPosMatrix k hk ℓ).submatrix (Subtype.val : {σ : SpinConfig k // hammingWeight σ = r} →
          SpinConfig k) Subtype.val).PosSemidef) ∧ (ℓ H).re = r } := (rfl)

/-- Soundness of `(3.6) + (5.2)`. -/
theorem momentLowerBound_le_rdmMomentLowerBound_and_groundStateEnergy {N d k : ℕ}
    (hk : k ≤ N) {H : PauliAlgebra N} (hH : IsSelfAdjoint H) (hdeg : pauliDeg H ≤ 2 * d) :
    momentLowerBound H d ≤ rdmMomentLowerBound H d k hk ∧
      rdmMomentLowerBound H d k hk ≤ groundStateEnergy H := by
  obtain ⟨ℓ₀, hℓ₀, hℓ₀eq⟩ := exists_isState_eq_groundStateEnergy hH
  exact rdmMomentLowerBound_def H d k hk ▸ moment_relaxation_sound hdeg
    (fun _ ⟨ℓ, hℓ, _, h⟩ ↦ ⟨ℓ, hℓ, h⟩) ⟨ℓ₀, isMomentFeasible_of_isState hℓ₀,
      posSemidef_rdmPosMatrix_of_isState k hk hℓ₀, hℓ₀eq⟩
/-- Soundness of the `U(1)` + `s_{yz}` half-sector RDM-strengthened relaxation (§5.1, L798). -/
theorem rdmHalfSectorMomentLowerBound_sound {N d k : ℕ} (hk : k ≤ N) {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) (hdeg : pauliDeg H ≤ 2 * d)
    (hU1 : ∀ θ : ℝ, zRotAut θ H = H) (hsyz : signFlipYZ N H = H) :
    momentLowerBound H d ≤ rdmMomentLowerBound H d k hk ∧ rdmMomentLowerBound H d k hk ≤
      rdmHalfSectorMomentLowerBound H d k hk ∧ rdmHalfSectorMomentLowerBound H d k hk ≤
      groundStateEnergy H := by
  obtain ⟨ℓ₀, hℓ₀_st, hℓ₀_eq, hℓ₀_U1, hℓ₀_syz, _, _, hℓ₀_half⟩ :=
    exists_u1_syz_groundState hk hH hU1 hsyz
  obtain ⟨b, hb⟩ := bddBelow_isMomentFeasible_energy hdeg
  have hmem := And.intro (isMomentFeasible_of_isState (d := d) hℓ₀_st)
    (And.intro hℓ₀_U1 (And.intro hℓ₀_syz (And.intro hℓ₀_half hℓ₀_eq)))
  rw [rdmMomentLowerBound_def, rdmHalfSectorMomentLowerBound_def]
  refine ⟨(momentLowerBound_le_rdmMomentLowerBound_and_groundStateEnergy hk hH hdeg).1,
    le_csInf ⟨_, ℓ₀, hmem⟩ fun r ⟨ℓ, hℓ, hℓU1, hℓsyz, hhalf, heq⟩ ↦ csInf_le
      ⟨b, fun s ⟨ℓ', hℓ', _, heq'⟩ ↦ hb ⟨ℓ', hℓ', heq'⟩⟩ ⟨ℓ, hℓ,
        (posSemidef_rdmPosMatrix_iff_half_sectors_of_u1Invariant k hk ℓ hℓU1 hℓsyz).mpr hhalf,
        heq⟩, csInf_le ⟨b, fun r ⟨ℓ, hℓ, _, _, _, heq⟩ ↦ hb ⟨ℓ, hℓ, heq⟩⟩ ⟨ℓ₀, hmem⟩⟩

/-- RDM and half-sector soundness instantiated on all four Heisenberg models (`1 ≤ d`). -/
theorem rdmMomentLowerBound_heisenberg_all {L d : ℕ} [NeZero L] (hd : 1 ≤ d) (J₂ : ℝ) :
    let P {N : ℕ} (H : PauliAlgebra N) := ∀ k (hk : k ≤ N), momentLowerBound H d ≤
      rdmMomentLowerBound H d k hk ∧ rdmMomentLowerBound H d k hk ≤
      rdmHalfSectorMomentLowerBound H d k hk ∧ rdmHalfSectorMomentLowerBound H d k hk ≤
      groundStateEnergy H
    P (heisenberg1D L) ∧ P (heisenbergJ1J2_1D L J₂) ∧
      P (heisenberg2D L) ∧ P (heisenbergJ1J2_2D L J₂) := by
  have mk {N : ℕ} (H : PauliAlgebra N) (h1 : IsSelfAdjoint H) (h2 : pauliDeg H ≤ 2)
      (h3 : ∀ θ : ℝ, zRotAut θ H = H) (h4 : signFlipYZ N H = H) (k : ℕ) (hk : k ≤ N) :=
    rdmHalfSectorMomentLowerBound_sound (d := d) hk h1 (h2.trans (by omega)) h3 h4
  exact ⟨mk _ (isSelfAdjoint_heisenberg1D L) (pauliDeg_heisenberg1D_le L)
      (fun θ ↦ zRotAut_heisenberg1D θ L) (signFlipYZ_heisenberg1D L),
    mk _ (isSelfAdjoint_heisenbergJ1J2_1D L J₂) (pauliDeg_heisenbergJ1J2_1D_le L J₂)
      (fun θ ↦ zRotAut_heisenbergJ1J2_1D θ L J₂) (signFlipYZ_heisenbergJ1J2_1D L J₂),
    mk _ (isSelfAdjoint_heisenberg2D L) (pauliDeg_heisenberg2D_le L)
      (fun θ ↦ zRotAut_heisenberg2D θ L) (signFlipYZ_heisenberg2D L),
    mk _ (isSelfAdjoint_heisenbergJ1J2_2D L J₂) (pauliDeg_heisenbergJ1J2_2D_le L J₂)
      (fun θ ↦ zRotAut_heisenbergJ1J2_2D θ L J₂) (signFlipYZ_heisenbergJ1J2_2D L J₂)⟩
end RDMStrengthening

/-! ### 2. State Optimality Conditions (§5.2, Theorem 5.1, Remark L896–898) -/
section StateOptimality
/-- Second-order state optimality dissipator matrix on a finite Pauli-string basis `B` (`(5.6)`). -/
noncomputable def dissipatorMatrix {N : ℕ} (H : PauliAlgebra N) (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : Matrix B B ℂ := Matrix.of fun v w ↦ ℓ (pauliMonomial v.1 * H *
  star (pauliMonomial w.1) - (1 / 2 : ℂ) • (H * (pauliMonomial v.1 * star (pauliMonomial w.1)) +
    (pauliMonomial v.1 * star (pauliMonomial w.1)) * H))
theorem dissipatorMatrix_def {N : ℕ} (H : PauliAlgebra N) (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) : dissipatorMatrix H B ℓ = Matrix.of fun v w ↦ ℓ (pauliMonomial v.1
      * H * star (pauliMonomial w.1) - (1 / 2 : ℂ) • (H * (pauliMonomial v.1 *
      star (pauliMonomial w.1)) + (pauliMonomial v.1 * star (pauliMonomial w.1)) * H)) := (rfl)
@[simp, grind =] theorem dissipatorMatrix_apply {N : ℕ} (H : PauliAlgebra N)
    (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : B) :
    dissipatorMatrix H B ℓ v w = ℓ (pauliMonomial v.1 * H * star (pauliMonomial w.1) - (1 / 2 : ℂ) •
      (H * (pauliMonomial v.1 * star (pauliMonomial w.1)) + (pauliMonomial v.1 *
        star (pauliMonomial w.1)) * H)) := (rfl)
theorem dissipatorMatrix_apply_eq {N : ℕ} (H : PauliAlgebra N) (B : Finset (PauliString N))
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) (v w : B) : dissipatorMatrix H B ℓ v w = ℓ (pauliMonomial v.1 *
      H * pauliMonomial w.1 - (1 / 2 : ℂ) • (H * (pauliMonomial v.1 * pauliMonomial w.1) +
        (pauliMonomial v.1 * pauliMonomial w.1) * H)) := by
  simp only [dissipatorMatrix_apply, star_pauliMonomial]

/-- When `pauliDeg H + pauliStringDeg u ≤ 2 * d`, `(5.5)` depends only on `2d`-moments. -/
theorem commutator_momentFunctionalOfVec_eq {N d : ℕ} (H : PauliAlgebra N)
    (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ) {u : PauliString N} (hu : pauliDeg H + pauliStringDeg u ≤ 2 * d) :
    momentFunctionalOfVec (d := d) (fun w ↦ ℓ (pauliMonomial w.1))
      (H * pauliMonomial u - pauliMonomial u * H) = ℓ (H * pauliMonomial u - pauliMonomial u * H) :=
  momentFunctionalOfVec_eq_of_pauliDeg_le ℓ <| (pauliDeg_sub_le _ _).trans <| max_le
    ((pauliDeg_mul_le _ _).trans (by rw [pauliDeg_pauliMonomial]; exact hu))
    ((pauliDeg_mul_le _ _).trans (by rw [pauliDeg_pauliMonomial]; omega))
/-- When `∀ u ∈ B, pauliDeg H + 2 * pauliStringDeg u ≤ 2 * d`, `(5.6)` uses only `2d`-moments. -/
theorem dissipatorMatrix_momentFunctionalOfVec_eq {N d : ℕ} (H : PauliAlgebra N)
    (B : Finset (PauliString N)) (ℓ : PauliAlgebra N →ₗ[ℂ] ℂ)
    (hB : ∀ u ∈ B, pauliDeg H + 2 * pauliStringDeg u ≤ 2 * d) : dissipatorMatrix H B
      (momentFunctionalOfVec (d := d) fun w ↦ ℓ (pauliMonomial w.1)) = dissipatorMatrix H B ℓ := by
  ext v w; simp only [dissipatorMatrix_apply]; have hv := hB v.1 v.2; have hw := hB w.1 w.2
  have hvw : pauliDeg (pauliMonomial v.1 * star (pauliMonomial w.1)) ≤ pauliStringDeg v.1 +
      pauliStringDeg w.1 := (pauliDeg_mul_le _ _).trans
    (by rw [pauliDeg_star, pauliDeg_pauliMonomial, pauliDeg_pauliMonomial])
  exact momentFunctionalOfVec_eq_of_pauliDeg_le ℓ <| (pauliDeg_sub_le _ _).trans <| max_le
    ((pauliDeg_mul_le _ _).trans ((Nat.add_le_add (pauliDeg_mul_le _ _) le_rfl).trans (by
      rw [pauliDeg_star, pauliDeg_pauliMonomial, pauliDeg_pauliMonomial]; omega)))
    ((pauliDeg_smul_le _ _).trans ((pauliDeg_add_le _ _).trans (max_le
      ((pauliDeg_mul_le _ _).trans (by omega)) ((pauliDeg_mul_le _ _).trans (by omega)))))

/-- **Theorem 5.1 (`lso`, eq. `(5.3)`):** every minimizing state satisfies `ℓ([H, f]) = 0`. -/
theorem groundState_commutator_eq_zero {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) (hGS : (ℓ H).re = groundStateEnergy H)
    (f : PauliAlgebra N) : ℓ (H * f - f * H) = 0 :=
  StarAlgebra.commutator_eq_zero_of_isMin hℓ hH
    (fun _ hψ ↦ hGS ▸ groundStateEnergy_le_state hH hψ) f
/-- **Theorem 5.1 (`pso`, eq. `(5.4)`):** every minimizing state satisfies `(5.4)`. -/
theorem groundState_dissipator_nonneg {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) (hGS : (ℓ H).re = groundStateEnergy H)
    (f : PauliAlgebra N) :
    0 ≤ ℓ (f * H * star f - (1 / 2 : ℂ) • (H * (f * star f) + (f * star f) * H)) :=
  StarAlgebra.dissipator_nonneg_of_isMin hℓ hH (fun _ hψ ↦ hGS ▸ groundStateEnergy_le_state hH hψ) f
/-- **Linear state optimality (`lso1`, eq. `(5.5)`):** `ℓ([H, u]) = 0` on monomials `u`. -/
theorem groundState_commutator_monomial_eq_zero {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) (hGS : (ℓ H).re = groundStateEnergy H)
    (u : PauliString N) : ℓ (H * pauliMonomial u - pauliMonomial u * H) = 0 :=
  groundState_commutator_eq_zero hH hℓ hGS (pauliMonomial u)
/-- **PSD state optimality (`pso1`, eq. `(5.6)`):** `dissipatorMatrix H B ℓ` is PSD. -/
theorem groundState_posSemidef_dissipatorMatrix {N : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hℓ : StarAlgebra.IsState ℓ) (hGS : (ℓ H).re = groundStateEnergy H)
    (B : Finset (PauliString N)) : (dissipatorMatrix H B ℓ).PosSemidef := by
  simpa [dissipatorMatrix_def] using StarAlgebra.posSemidef_dissipatorMatrix_of_isMin hℓ hH
    (fun _ hψ ↦ hGS ▸ groundStateEnergy_le_state hH hψ) (fun v : B ↦ pauliMonomial v.1)

/-- Moment relaxation `(3.6)` strengthened by state optimality `(5.5)` and `(5.6)` on `B`. -/
noncomputable def stateOptMomentLowerBound {N : ℕ} (H : PauliAlgebra N) (d : ℕ)
    (B : Finset (PauliString N)) : ℝ := sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
  IsMomentFeasible N d ℓ ∧ (∀ u ∈ B, ℓ (H * pauliMonomial u - pauliMonomial u * H) = 0) ∧
  (dissipatorMatrix H B ℓ).PosSemidef ∧ (ℓ H).re = r }
theorem stateOptMomentLowerBound_def {N : ℕ} (H : PauliAlgebra N) (d : ℕ)
    (B : Finset (PauliString N)) : stateOptMomentLowerBound H d B = sInf { r : ℝ | ∃ ℓ :
      PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧ (∀ u ∈ B, ℓ (H * pauliMonomial u -
        pauliMonomial u * H) = 0) ∧ (dissipatorMatrix H B ℓ).PosSemidef ∧ (ℓ H).re = r } := (rfl)
/-- Combined RDM `(5.2)` + state optimality `(5.5)–(5.6)` strengthened moment relaxation. -/
noncomputable def fullStrengthenedLowerBound {N : ℕ} (H : PauliAlgebra N) (d k : ℕ) (hk : k ≤ N)
    (B : Finset (PauliString N)) : ℝ := sInf { r : ℝ | ∃ ℓ : PauliAlgebra N →ₗ[ℂ] ℂ,
  IsMomentFeasible N d ℓ ∧ (rdmPosMatrix k hk ℓ).PosSemidef ∧ (∀ u ∈ B, ℓ (H * pauliMonomial u -
    pauliMonomial u * H) = 0) ∧ (dissipatorMatrix H B ℓ).PosSemidef ∧ (ℓ H).re = r }
theorem fullStrengthenedLowerBound_def {N : ℕ} (H : PauliAlgebra N) (d k : ℕ) (hk : k ≤ N)
    (B : Finset (PauliString N)) : fullStrengthenedLowerBound H d k hk B = sInf { r : ℝ | ∃ ℓ :
      PauliAlgebra N →ₗ[ℂ] ℂ, IsMomentFeasible N d ℓ ∧ (rdmPosMatrix k hk ℓ).PosSemidef ∧
      (∀ u ∈ B, ℓ (H * pauliMonomial u - pauliMonomial u * H) = 0) ∧
      (dissipatorMatrix H B ℓ).PosSemidef ∧ (ℓ H).re = r } := (rfl)

/-- Soundness of adding `(5.5)–(5.6)` to `(3.6)`. -/
theorem stateOptMomentLowerBound_sound {N d : ℕ} {H : PauliAlgebra N} (hH : IsSelfAdjoint H)
    (hdeg : pauliDeg H ≤ 2 * d) (B : Finset (PauliString N)) :
    momentLowerBound H d ≤ stateOptMomentLowerBound H d B ∧
      stateOptMomentLowerBound H d B ≤ groundStateEnergy H := by
  obtain ⟨ℓ₀, hℓ₀, hℓ₀eq⟩ := exists_isState_eq_groundStateEnergy hH
  exact stateOptMomentLowerBound_def H d B ▸ moment_relaxation_sound hdeg
    (fun _ ⟨ℓ, hℓ, _, _, heq⟩ ↦ ⟨ℓ, hℓ, heq⟩) ⟨ℓ₀, isMomentFeasible_of_isState hℓ₀, fun u _ ↦
      groundState_commutator_monomial_eq_zero hH hℓ₀ hℓ₀eq u,
      groundState_posSemidef_dissipatorMatrix hH hℓ₀ hℓ₀eq B, hℓ₀eq⟩
/-- Soundness of combining `(3.6)`, `(5.2)`, `(5.5)`, and `(5.6)`. -/
theorem fullStrengthenedLowerBound_sound {N d k : ℕ} (hk : k ≤ N) {H : PauliAlgebra N}
    (hH : IsSelfAdjoint H) (hdeg : pauliDeg H ≤ 2 * d) (B : Finset (PauliString N)) :
    momentLowerBound H d ≤ fullStrengthenedLowerBound H d k hk B ∧
      fullStrengthenedLowerBound H d k hk B ≤ groundStateEnergy H := by
  obtain ⟨ℓ₀, hℓ₀, hℓ₀eq⟩ := exists_isState_eq_groundStateEnergy hH
  exact fullStrengthenedLowerBound_def H d k hk B ▸ moment_relaxation_sound hdeg
    (fun _ ⟨ℓ, hℓ, _, _, _, heq⟩ ↦ ⟨ℓ, hℓ, heq⟩) ⟨ℓ₀, isMomentFeasible_of_isState hℓ₀,
      posSemidef_rdmPosMatrix_of_isState k hk hℓ₀, fun u _ ↦
        groundState_commutator_monomial_eq_zero hH hℓ₀ hℓ₀eq u,
      groundState_posSemidef_dissipatorMatrix hH hℓ₀ hℓ₀eq B, hℓ₀eq⟩

private lemma dissipator_entry_eq_zero_of_signAut {N : ℕ} {H : PauliAlgebra N}
    {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (φ : PauliAlgebra N ≃⋆ₐ[ℂ] PauliAlgebra N) (hφH : φ H = H)
    (hφℓ : ∀ x, ℓ (φ x) = ℓ x) {χ : PauliString N → ℤˣ} (hφ_mon : ∀ p, φ (pauliMonomial p) =
      ((χ p : ℤ) : ℂ) • pauliMonomial p) {v w : PauliString N} (hvw : χ v ≠ χ w) :
    ℓ (pauliMonomial v * H * pauliMonomial w - (1 / 2 : ℂ) • (H * (pauliMonomial v *
      pauliMonomial w) + (pauliMonomial v * pauliMonomial w) * H)) = 0 := by
  let D := pauliMonomial v * H * pauliMonomial w - (1 / 2 : ℂ) •
    (H * (pauliMonomial v * pauliMonomial w) + (pauliMonomial v * pauliMonomial w) * H)
  have hcw : ((χ w : ℤ) : ℂ) * ((χ v : ℤ) : ℂ) = -1 := by
    rcases Int.units_eq_one_or (χ v) with hv | hv <;>
      rcases Int.units_eq_one_or (χ w) with hw | hw <;> simp_all
  have hmul (X : PauliAlgebra N) (hX : φ X = X) : φ (pauliMonomial v * X * pauliMonomial w) =
      -(pauliMonomial v * X * pauliMonomial w) := by
    simp only [map_mul, hX, hφ_mon, smul_mul_assoc, mul_smul_comm, smul_smul, hcw, neg_one_smul]
  have hφ_vw : φ (pauliMonomial v * pauliMonomial w) = -(pauliMonomial v * pauliMonomial w) := by
    simpa using hmul 1 (map_one φ)
  have hφD : φ D = -D := by
    simp only [D, map_sub, map_smul, map_add]; rw [hmul H hφH]; simp only [map_mul, hφH]
    rw [show φ (pauliMonomial v) * φ (pauliMonomial w) = -(pauliMonomial v * pauliMonomial w) by
      simpa [map_mul] using hφ_vw, mul_neg, neg_mul]; module
  have heq := hφℓ D; rw [hφD, map_neg] at heq
  exact (mul_eq_zero.mp (by linear_combination -heq : (2 : ℂ) * ℓ D = 0)).resolve_left (by norm_num)

/-- **Remark (L896–898), off-diagonal vanishing** of `(5.6)` across distinct `modelSignClass`. -/
theorem dissipatorMatrix_eq_zero_of_modelSignClass_ne {N : ℕ} {H : PauliAlgebra N}
    (B : Finset (PauliString N)) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ} (hxyH : signFlipXY N H = H)
    (hyzH : signFlipYZ N H = H) (hxyℓ : ∀ x, ℓ (signFlipXY N x) = ℓ x)
    (hyzℓ : ∀ x, ℓ (signFlipYZ N x) = ℓ x)
    {v w : B} (hvw : modelSignClass v.1 ≠ modelSignClass w.1) :
    dissipatorMatrix H B ℓ v w = 0 := by
  have hdiff : (modelSignSig v.1).1 ≠ (modelSignSig w.1).1 ∨ (modelSignSig v.1).2.1 ≠
      (modelSignSig w.1).2.1 := by by_contra hb; push Not at hb; exact hvw (by
    simp [modelSignClass_def, modelSignSig_def] at hb ⊢; simp [hb.1, hb.2])
  rw [dissipatorMatrix_apply_eq]; rcases hdiff with hxy | hyz
  · exact dissipator_entry_eq_zero_of_signAut (signFlipXY N) hxyH hxyℓ signFlipXY_pauliMonomial hxy
  · exact dissipator_entry_eq_zero_of_signAut (signFlipYZ N) hyzH hyzℓ signFlipYZ_pauliMonomial hyz

private def dissipatorSignEquiv {N : ℕ} (B : Finset (PauliString N)) (i : Fin 4) :
    ↥(signSubbasis B i) ≃ { v : B // modelSignClass v.1 = i } where
  toFun v := ⟨⟨v.1, (mem_signSubbasis.mp v.2).1⟩, (mem_signSubbasis.mp v.2).2⟩
  invFun v := ⟨v.1.1, mem_signSubbasis.mpr ⟨v.1.2, v.2⟩⟩; left_inv _ := rfl; right_inv _ := rfl

/-- **Remark (L896–898), block-diagonalization** of `(5.6)` into 4 `signSubbasis` blocks. -/
theorem posSemidef_dissipatorMatrix_iff_forall_signSubbasis {N : ℕ} {H : PauliAlgebra N}
    (B : Finset (PauliString N)) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
    (hxyH : signFlipXY N H = H) (hyzH : signFlipYZ N H = H)
    (hxyℓ : ∀ x, ℓ (signFlipXY N x) = ℓ x) (hyzℓ : ∀ x, ℓ (signFlipYZ N x) = ℓ x) :
    (dissipatorMatrix H B ℓ).PosSemidef ↔ ∀ i : Fin 4,
      (dissipatorMatrix H (signSubbasis B i) ℓ).PosSemidef := by
  rw [posSemidef_iff_forall_submatrix_of_blockDiag (fun v : B ↦ modelSignClass v.1)
    (fun _ _ hvw ↦ dissipatorMatrix_eq_zero_of_modelSignClass_ne B hxyH hyzH hxyℓ hyzℓ hvw)]
  exact forall_congr' fun i ↦ by rw [show dissipatorMatrix H (signSubbasis B i) ℓ =
    ((dissipatorMatrix H B ℓ).submatrix Subtype.val Subtype.val).submatrix
      (dissipatorSignEquiv B i) (dissipatorSignEquiv B i) from rfl, posSemidef_submatrix_equiv]

/-- Block-diagonalization of `(5.6)` on all four Heisenberg models under `s_{xy}, s_{yz}`. -/
theorem posSemidef_dissipatorMatrix_heisenberg_blocks {L : ℕ} [NeZero L] (J₂ : ℝ) :
    let Q {N : ℕ} (H : PauliAlgebra N) := ∀ (B : Finset (PauliString N))
      {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}, (∀ x, ℓ (signFlipXY N x) = ℓ x) →
      (∀ x, ℓ (signFlipYZ N x) = ℓ x) → ((dissipatorMatrix H B ℓ).PosSemidef ↔
        ∀ i : Fin 4, (dissipatorMatrix H (signSubbasis B i) ℓ).PosSemidef)
    Q (heisenberg1D L) ∧ Q (heisenbergJ1J2_1D L J₂) ∧
      Q (heisenberg2D L) ∧ Q (heisenbergJ1J2_2D L J₂) := by
  have mk {N : ℕ} (H : PauliAlgebra N) (h1 : signFlipXY N H = H) (h2 : signFlipYZ N H = H)
      (B : Finset (PauliString N)) {ℓ : PauliAlgebra N →ₗ[ℂ] ℂ}
      (hxy : ∀ x, ℓ (signFlipXY N x) = ℓ x) (hyz : ∀ x, ℓ (signFlipYZ N x) = ℓ x) :=
    posSemidef_dissipatorMatrix_iff_forall_signSubbasis B h1 h2 hxy hyz
  exact ⟨mk _ (signFlipXY_heisenberg1D L) (signFlipYZ_heisenberg1D L),
    mk _ (signFlipXY_heisenbergJ1J2_1D L J₂) (signFlipYZ_heisenbergJ1J2_1D L J₂),
    mk _ (signFlipXY_heisenberg2D L) (signFlipYZ_heisenberg2D L),
    mk _ (signFlipXY_heisenbergJ1J2_2D L J₂) (signFlipYZ_heisenbergJ1J2_2D L J₂)⟩
end StateOptimality

/-! ### 3. Section 6 Observables and Ground-State Expectation Bounds -/
section Observables
/-- First-neighbor spin correlation observable `C(1) = (1/4) σ₀^x σ₁^x` (§6.1, L1004). -/
noncomputable def firstNeighborCorr (L : ℕ) [NeZero L] : PauliAlgebra L :=
  (1 / 4 : ℂ) • (sigma (0 : Fin L) .x * sigma (1 : Fin L) .x)
theorem firstNeighborCorr_def (L : ℕ) [NeZero L] :
    firstNeighborCorr L = (1 / 4 : ℂ) • (sigma (0 : Fin L) .x * sigma (1 : Fin L) .x) := (rfl)
/-- Second-neighbor spin correlation observable `C(2) = (1/4) σ₀^x σ₂^x` (§6.1, L1035). -/
noncomputable def secondNeighborCorr (L : ℕ) [NeZero L] : PauliAlgebra L :=
  (1 / 4 : ℂ) • (sigma (0 : Fin L) .x * sigma (2 : Fin L) .x)
theorem secondNeighborCorr_def (L : ℕ) [NeZero L] :
    secondNeighborCorr L = (1 / 4 : ℂ) • (sigma (0 : Fin L) .x * sigma (2 : Fin L) .x) := (rfl)
/-- Maximum-distance 2D correlation observable `C(L/2, L/2)` on `L × L` (§6.2, L1230). -/
noncomputable def maxDistCorr2D (L : ℕ) [NeZero L] : PauliAlgebra (L * L) :=
  (1 / 4 : ℂ) • (sigma2D (0 : Fin L) 0 .x * sigma2D ⟨L / 2, Nat.div_lt_self (NeZero.pos L)
    one_lt_two⟩ ⟨L / 2, Nat.div_lt_self (NeZero.pos L) one_lt_two⟩ .x)
theorem maxDistCorr2D_def (L : ℕ) [NeZero L] : maxDistCorr2D L = (1 / 4 : ℂ) • (sigma2D (0 : Fin L)
    0 .x * sigma2D ⟨L / 2, Nat.div_lt_self (NeZero.pos L) one_lt_two⟩
      ⟨L / 2, Nat.div_lt_self (NeZero.pos L) one_lt_two⟩ .x) := (rfl)
/-- Staggered structure factor observable `S(π, π)` (§6.1, L1143). -/
noncomputable def staggeredStructureFactor (L : ℕ) : PauliAlgebra L := (1 / (4 * (L : ℂ) ^ 2)) •
  ∑ i : Fin L, ∑ j : Fin L, ((-1 : ℂ) ^ (i.1 + j.1)) • ∑ a : PauliAxis, sigma i a * sigma j a
theorem staggeredStructureFactor_def (L : ℕ) : staggeredStructureFactor L =
    (1 / (4 * (L : ℂ) ^ 2)) • ∑ i : Fin L, ∑ j : Fin L, ((-1 : ℂ) ^ (i.1 + j.1)) •
      ∑ a : PauliAxis, sigma i a * sigma j a := (rfl)

private lemma isSelfAdjoint_sigma_mul_sigma {N : ℕ} (i j : Fin N) (a : PauliAxis) :
    IsSelfAdjoint (sigma i a * sigma j a) := by
  by_cases hij : i = j
  · subst hij; simp [IsSelfAdjoint]
  · rw [IsSelfAdjoint, star_mul, star_sigma, star_sigma, sigma_mul_comm_of_ne (Ne.symm hij)]
private lemma pauliDeg_scaled_sigma_mul_le {N : ℕ} (c : ℂ) (i j : Fin N) (a : PauliAxis) :
    pauliDeg (c • (sigma i a * sigma j a)) ≤ 2 :=
  (pauliDeg_smul_le _ _).trans ((pauliDeg_mul_le _ _).trans (by simp))
theorem isSelfAdjoint_firstNeighborCorr (L : ℕ) [NeZero L] : IsSelfAdjoint (firstNeighborCorr L) :=
  firstNeighborCorr_def L ▸ IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
    (isSelfAdjoint_sigma_mul_sigma 0 1 .x)
theorem isSelfAdjoint_secondNeighborCorr (L : ℕ) [NeZero L] :
    IsSelfAdjoint (secondNeighborCorr L) := secondNeighborCorr_def L ▸
  IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (isSelfAdjoint_sigma_mul_sigma 0 2 .x)
theorem isSelfAdjoint_maxDistCorr2D (L : ℕ) [NeZero L] : IsSelfAdjoint (maxDistCorr2D L) := by
  rw [maxDistCorr2D_def, sigma2D_def, sigma2D_def]
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (isSelfAdjoint_sigma_mul_sigma _ _ .x)
theorem isSelfAdjoint_staggeredStructureFactor (L : ℕ) :
    IsSelfAdjoint (staggeredStructureFactor L) := staggeredStructureFactor_def L ▸
  IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (isSelfAdjoint_sum Finset.univ fun i _ ↦
    isSelfAdjoint_sum Finset.univ fun j _ ↦ IsSelfAdjoint.smul (by simp [IsSelfAdjoint])
      (isSelfAdjoint_sum Finset.univ fun a _ ↦ isSelfAdjoint_sigma_mul_sigma i j a))
theorem pauliDeg_firstNeighborCorr_le (L : ℕ) [NeZero L] : pauliDeg (firstNeighborCorr L) ≤ 2 :=
  firstNeighborCorr_def L ▸ pauliDeg_scaled_sigma_mul_le _ 0 1 .x
theorem pauliDeg_secondNeighborCorr_le (L : ℕ) [NeZero L] : pauliDeg (secondNeighborCorr L) ≤ 2 :=
  secondNeighborCorr_def L ▸ pauliDeg_scaled_sigma_mul_le _ 0 2 .x
theorem pauliDeg_maxDistCorr2D_le (L : ℕ) [NeZero L] : pauliDeg (maxDistCorr2D L) ≤ 2 := by
  rw [maxDistCorr2D_def, sigma2D_def, sigma2D_def]; exact pauliDeg_scaled_sigma_mul_le _ _ _ .x
theorem pauliDeg_staggeredStructureFactor_le (L : ℕ) : pauliDeg (staggeredStructureFactor L) ≤ 2 :=
  staggeredStructureFactor_def L ▸ (pauliDeg_smul_le _ _).trans ((pauliDeg_sum_le _ _).trans
    (Finset.sup_le fun _ _ ↦ (pauliDeg_sum_le _ _).trans (Finset.sup_le fun _ _ ↦
    (pauliDeg_smul_le _ _).trans ((pauliDeg_sum_le _ _).trans (Finset.sup_le fun _ _ ↦
    (pauliDeg_mul_le _ _).trans (by simp))))))

/-- Any ground state `ψ` of `H` satisfies the SDP observable bounds `(3.7)` for all four
Section 6 observables whenever `1 ≤ d`. -/
theorem groundState_observables_mem_bounds {L d : ℕ} [NeZero L] (hd : 1 ≤ d) :
    let B {N : ℕ} (H O : PauliAlgebra N) (E_lb E_ub : ℝ) (ψ : SpinConfig N → ℂ) :=
      (∑ σ : SpinConfig N, ‖ψ σ‖ ^ 2 = 1) → (groundStateFunctional ψ H).re = groundStateEnergy H →
      E_lb ≤ groundStateEnergy H ∧ groundStateEnergy H ≤ E_ub →
      observableMomentLower H O d E_lb E_ub ≤ (groundStateFunctional ψ O).re ∧
        (groundStateFunctional ψ O).re ≤ observableMomentUpper H O d E_lb E_ub
    (∀ {H : PauliAlgebra L} {E_lb E_ub : ℝ} {ψ : SpinConfig L → ℂ},
      B H (firstNeighborCorr L) E_lb E_ub ψ ∧ B H (secondNeighborCorr L) E_lb E_ub ψ ∧
      B H (staggeredStructureFactor L) E_lb E_ub ψ) ∧
    (∀ {H : PauliAlgebra (L * L)} {E_lb E_ub : ℝ} {ψ : SpinConfig (L * L) → ℂ},
      B H (maxDistCorr2D L) E_lb E_ub ψ) :=
  ⟨fun {_ _ _ _} ↦ ⟨fun hψ hGS hEb ↦ groundState_observable_mem_bounds
      ((pauliDeg_firstNeighborCorr_le L).trans (by omega)) hψ hGS hEb,
    fun hψ hGS hEb ↦ groundState_observable_mem_bounds
      ((pauliDeg_secondNeighborCorr_le L).trans (by omega)) hψ hGS hEb,
    fun hψ hGS hEb ↦ groundState_observable_mem_bounds
      ((pauliDeg_staggeredStructureFactor_le L).trans (by omega)) hψ hGS hEb⟩,
    fun {_ _ _ _} hψ hGS hEb ↦ groundState_observable_mem_bounds
      ((pauliDeg_maxDistCorr2D_le L).trans (by omega)) hψ hGS hEb⟩
end Observables

/-! ### 4. Concrete `N = 2` Singlet Joint Non-Vacuity Witness -/
section SingletWitness
/-- Explicit `N = 2` spin-singlet vector `(|01⟩ - |10⟩) / √2`. -/
noncomputable def psiSinglet : SpinConfig 2 → ℂ := fun σ ↦ if σ 0 = 0 ∧ σ 1 = 1 then
  (1 / Real.sqrt 2 : ℂ) else if σ 0 = 1 ∧ σ 1 = 0 then -(1 / Real.sqrt 2 : ℂ) else 0
theorem psiSinglet_def : psiSinglet = fun σ : SpinConfig 2 ↦ if σ 0 = 0 ∧ σ 1 = 1 then
  (1 / Real.sqrt 2 : ℂ) else if σ 0 = 1 ∧ σ 1 = 0 then -(1 / Real.sqrt 2 : ℂ) else 0 := (rfl)
@[simp, grind =] theorem psiSinglet_apply (σ : SpinConfig 2) : psiSinglet σ = if σ 0 = 0 ∧ σ 1 = 1
  then (1 / Real.sqrt 2 : ℂ) else if σ 0 = 1 ∧ σ 1 = 0 then -(1 / Real.sqrt 2 : ℂ) else 0 := (rfl)

private def spin2Equiv : SpinConfig 2 ≃ Fin 2 × Fin 2 := ⟨fun σ ↦ (σ 0, σ 1), fun p ↦ ![p.1, p.2],
  fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl, fun _ ↦ rfl⟩
private lemma sum_spinConfig2 {M : Type*} [AddCommMonoid M] (f : SpinConfig 2 → M) :
    ∑ σ : SpinConfig 2, f σ = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [Fintype.sum_equiv spin2Equiv f (fun p ↦ f ![p.1, p.2]) (fun σ ↦ by
    rw [← spin2Equiv.left_inv σ]; rfl), Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]; abel

/-- Normalization of `psiSinglet`: `∑ σ, ‖psiSinglet σ‖ ^ 2 = 1`. -/
theorem norm_sq_psiSinglet : ∑ σ : SpinConfig 2, ‖psiSinglet σ‖ ^ 2 = 1 := by
  rw [sum_spinConfig2]; simp only [psiSinglet_apply, cons_val_zero, cons_val_one]; norm_num

/-- Exact Pauli-string expectations of `psiSinglet`: `1` on `I`, `-1` on `σ₀ᵃ σ₁ᵃ`, else `0`. -/
theorem groundStateFunctional_psiSinglet_pauliMonomial (p : PauliString 2) :
    groundStateFunctional psiSinglet (pauliMonomial p) =
      if p 0 = p 1 then (if p 0 = none then 1 else -1) else 0 := by
  have hs : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hdot (M : SpinMatrix 2) : star psiSinglet ⬝ᵥ M.mulVec psiSinglet = (1 / 2 : ℂ) *
      (M ![0, 1] ![0, 1] - M ![0, 1] ![1, 0] - M ![1, 0] ![0, 1] + M ![1, 0] ![1, 0]) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, sum_spinConfig2]
    rw [show psiSinglet ![0, 0] = 0 by simp, show psiSinglet ![1, 1] = 0 by simp, show psiSinglet
      ![0, 1] = ((1 / Real.sqrt 2 : ℝ) : ℂ) by simp, show psiSinglet ![1, 0] = -((1 /
      Real.sqrt 2 : ℝ) : ℂ) by simp]; simp only [star_zero, zero_mul, mul_zero, zero_add,
      add_zero, star_neg, Complex.star_def, conj_ofReal]
    linear_combination (M ![0, 1] ![0, 1] - M ![0, 1] ![1, 0] - M ![1, 0] ![0, 1] +
      M ![1, 0] ![1, 0]) * hs
  rw [groundStateFunctional_apply, pauliRep_pauliMonomial, hdot]
  simp only [tensorDiagMatrix_apply, Fin.prod_univ_two, cons_val_zero, cons_val_one, Fin.isValue]
  rcases p 0 with _ | a <;> rcases p 1 with _ | b
  · simp [pauliOptionMatrix_none]; norm_num
  · cases b <;> simp [pauliOptionMatrix_none, pauliOptionMatrix_some, pauliMatrix_x, pauliMatrix_y,
      pauliMatrix_z]
  · cases a <;> simp [pauliOptionMatrix_none, pauliOptionMatrix_some, pauliMatrix_x, pauliMatrix_y,
      pauliMatrix_z]
  · cases a <;> cases b <;> simp [pauliOptionMatrix_some, pauliMatrix_x, pauliMatrix_y,
      pauliMatrix_z] <;> ring

private lemma pauliMonomial_two_eq (u v : Option PauliAxis) :
    sigmaOption (0 : Fin 2) u * sigmaOption 1 v = pauliMonomial ![u, v] := by
  rw [pauliMonomial_def, List.finRange_succ, List.finRange_succ, List.finRange_zero]; simp
private lemma psiSinglet_pair_eq (a b : PauliAxis) : groundStateFunctional psiSinglet
    (sigma (0 : Fin 2) a * sigma 1 b) = if a = b then -1 else 0 := by
  rw [← sigmaOption_some 0 a, ← sigmaOption_some 1 b, pauliMonomial_two_eq,
    groundStateFunctional_psiSinglet_pauliMonomial]; simp
private lemma heisenberg1D_two_eq :
    heisenberg1D 2 = (1 / 2 : ℂ) • ∑ a : PauliAxis, sigma (0 : Fin 2) a * sigma 1 a := by
  rw [heisenberg1D_def, Fin.sum_univ_two, show (1 + 1 : Fin 2) = 0 by decide, show (0 + 1 : Fin 2)
    = 1 by decide, show (∑ a : PauliAxis, sigma (1 : Fin 2) a * sigma 0 a) = ∑ a : PauliAxis,
    sigma (0 : Fin 2) a * sigma 1 a from Finset.sum_congr rfl fun a _ ↦ sigma_mul_comm_of_ne
    (by decide : (1 : Fin 2) ≠ 0) a a, ← two_smul ℂ, smul_smul]; norm_num
private lemma groundStateFunctional_psiSinglet_heisenberg1D_two :
    (groundStateFunctional psiSinglet (heisenberg1D 2)).re = -3 / 2 := by
  rw [heisenberg1D_two_eq, map_smul, map_sum, smul_eq_mul]; simp only [psiSinglet_pair_eq,
    ↓reduceIte, Finset.sum_const, Finset.card_univ, card_pauliAxis, nsmul_eq_mul]; norm_num

/-- Exact ground-state energy `groundStateEnergy (heisenberg1D 2) = -3 / 2`. -/
theorem groundStateEnergy_heisenberg1D_two : groundStateEnergy (heisenberg1D 2) = -3 / 2 := by
  have hsohs : StarAlgebra.IsSumOfHermitianSquares (heisenberg1D 2 - ((-3 / 2 : ℝ) : ℂ) • 1) := by
    refine (StarAlgebra.isSumOfHermitianSquares_iff _).mpr ⟨3, fun a ↦ (1 / 2 : ℂ) •
      (sigma (0 : Fin 2) (![PauliAxis.x, .y, .z] a) + sigma 1 (![PauliAxis.x, .y, .z] a)), ?_⟩
    have hsq (a : PauliAxis) : star ((1 / 2 : ℂ) • (sigma (0 : Fin 2) a + sigma 1 a)) *
        ((1 / 2 : ℂ) • (sigma (0 : Fin 2) a + sigma 1 a)) =
        (1 / 2 : ℂ) • (1 + sigma 0 a * sigma 1 a) := by
      have h2 : (sigma (0 : Fin 2) a + sigma 1 a) * (sigma 0 a + sigma 1 a) =
          (2 : ℂ) • (1 + sigma 0 a * sigma 1 a) := by
        noncomm_ring; rw [sigma_sq, sigma_sq, sigma_mul_comm_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        module
      rw [star_smul, show star (1 / 2 : ℂ) = 1 / 2 by simp, star_add, star_sigma, star_sigma,
        smul_mul_assoc, mul_smul_comm, smul_smul, h2, smul_smul]; norm_num
    rw [Fin.sum_univ_three]; dsimp; simp only [hsq, heisenberg1D_two_eq, sum_pauliAxis]; module
  exact le_antisymm ((groundStateFunctional_apply psiSinglet _ ▸
    groundStateFunctional_psiSinglet_heisenberg1D_two) ▸ groundStateEnergy_le_rayleigh
    norm_sq_psiSinglet) ((isNonneg_sub_iff_le_groundStateEnergy (isSelfAdjoint_heisenberg1D 2)
    (-3 / 2)).mp ((isNonneg_iff_isSumOfHermitianSquares _).mpr hsohs))

private lemma singlet_inv_of_lin (f : PauliAlgebra 2 →ₗ[ℂ] PauliAlgebra 2)
    (hf : ∀ p : PauliString 2, groundStateFunctional psiSinglet (f (pauliMonomial p)) =
      groundStateFunctional psiSinglet (pauliMonomial p)) (x : PauliAlgebra 2) :
    groundStateFunctional psiSinglet (f x) = groundStateFunctional psiSinglet x := by
  nth_rw 1 [eq_sum_pauliCoeff x]; nth_rw 2 [eq_sum_pauliCoeff x]
  simp only [map_sum, map_smul, hf]
private lemma singlet_zRot (θ : ℝ) (x : PauliAlgebra 2) :
    groundStateFunctional psiSinglet (zRotAut θ x) = groundStateFunctional psiSinglet x := by
  let ℓ := groundStateFunctional psiSinglet
  refine singlet_inv_of_lin (zRotAut (N := 2) θ).toStarAlgHom.toAlgHom.toLinearMap (fun p ↦ ?_) x
  change ℓ (zRotAut θ (pauliMonomial p)) = ℓ (pauliMonomial p)
  have hpair (a b : PauliAxis) : ℓ (sigma (0 : Fin 2) a * sigma 1 b) = if a = b then -1 else 0 :=
    psiSinglet_pair_eq a b
  have hcs := Complex.cos_sq_add_sin_sq (θ : ℂ)
  have hz0 (a : PauliAxis) : ℓ (sigma (0 : Fin 2) a) = 0 := by
    dsimp only [ℓ]; rw [← sigmaOption_some 0 a, ← mul_one (sigmaOption 0 (some a)),
      ← sigmaOption_none 1, pauliMonomial_two_eq, groundStateFunctional_psiSinglet_pauliMonomial]
    simp
  have hz1 (b : PauliAxis) : ℓ (sigma (1 : Fin 2) b) = 0 := by
    dsimp only [ℓ]; rw [← sigmaOption_some 1 b, ← one_mul (sigmaOption 1 (some b)),
      ← sigmaOption_none 0, pauliMonomial_two_eq, groundStateFunctional_psiSinglet_pauliMonomial]
    simp
  have hp : pauliMonomial p = sigmaOption 0 (p 0) * sigmaOption 1 (p 1) := by
    rw [pauliMonomial_two_eq, show ![p 0, p 1] = p from funext fun i ↦ by fin_cases i <;> rfl]
  rw [hp, map_mul]; rcases p 0 with _ | a <;> rcases p 1 with _ | b <;>
    simp only [sigmaOption_none, sigmaOption_some, one_mul, mul_one, map_one]
  · cases b <;> simp [hz1]
  · cases a <;> simp [hz0]
  · cases a <;> cases b <;> simp only [zRotAut_sigma_x, zRotAut_sigma_y, zRotAut_sigma_z,
      ofReal_cos, ofReal_sin, map_sub, map_add, map_smul, sub_mul, mul_sub, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, smul_eq_mul, hpair, ↓reduceIte, reduceCtorEq, mul_zero,
      mul_neg, mul_one, neg_neg, sub_zero, zero_sub, add_zero, zero_add] <;>
      first | linear_combination -hcs | ring

/-- **Concrete `N = 2` singlet joint non-vacuity witness** satisfying normalization, exact energy
`-3 / 2`, `IsState`, `IsMomentFeasible`, all 6 symmetries, RDM `(5.2)` + `U(1)` half-sectors,
state optimality `(5.3)–(5.6)` + Remark L896 blocks, and exact `C(1) = -1 / 4`,
`S(π, π) = 3 / 4`. -/
theorem heisenberg1D_two_singlet_joint_witness (d : ℕ) :
    let H := heisenberg1D 2; let ℓ := groundStateFunctional psiSinglet
    (∑ σ : SpinConfig 2, ‖psiSinglet σ‖ ^ 2 = 1) ∧ groundStateEnergy H = -3 / 2 ∧
    (ℓ H).re = -3 / 2 ∧ StarAlgebra.IsState ℓ ∧ IsMomentFeasible 2 d ℓ ∧
    (∀ x, ℓ (signFlipXY 2 x) = ℓ x ∧ ℓ (signFlipYZ 2 x) = ℓ x ∧ ℓ (signFlipZX 2 x) = ℓ x) ∧
    ((∀ p : PauliString 2, hamSignSig p ≠ (1, 1, 1) → ℓ (pauliMonomial p) = 0) ∧
      (∀ a x, ℓ (hamSignFlip a x) = ℓ x)) ∧ (∀ k x, ℓ (trans1D k x) = ℓ x) ∧
    (∀ τ x, ℓ (permLinEquiv τ x) = ℓ x) ∧ (∀ x, ℓ (mirror1D 2 x) = ℓ x) ∧
    (∀ θ x, ℓ (zRotAut θ x) = ℓ x) ∧ ((rdmPosMatrix 2 le_rfl ℓ).PosSemidef ∧
      Commute (rdmPosMatrix 2 le_rfl ℓ) (totalMagZ 2) ∧ ∀ r : Fin 3, 2 * r.1 ≤ 2 →
      ((rdmPosMatrix 2 le_rfl ℓ).submatrix (Subtype.val :
        {σ : SpinConfig 2 // hammingWeight σ = r} → SpinConfig 2) Subtype.val).PosSemidef) ∧
    ((∀ f, ℓ (H * f - f * H) = 0) ∧ (∀ f, 0 ≤ ℓ (f * H * star f - (1 / 2 : ℂ) •
      (H * (f * star f) + (f * star f) * H))) ∧ (∀ (B : Finset (PauliString 2)), ∀ u ∈ B,
      ℓ (H * pauliMonomial u - pauliMonomial u * H) = 0) ∧ (∀ B : Finset (PauliString 2),
      (dissipatorMatrix H B ℓ).PosSemidef) ∧ (∀ (B : Finset (PauliString 2)) (i : Fin 4),
      (dissipatorMatrix H (signSubbasis B i) ℓ).PosSemidef)) ∧
    (ℓ (firstNeighborCorr 2) = -1 / 4 ∧ ℓ (staggeredStructureFactor 2) = 3 / 4) := by
  intro H ℓ; have hH_sa := isSelfAdjoint_heisenberg1D 2
  have hst : StarAlgebra.IsState ℓ := isState_groundStateFunctional norm_sq_psiSinglet
  have hGS : (ℓ H).re = groundStateEnergy H :=
    groundStateFunctional_psiSinglet_heisenberg1D_two.trans groundStateEnergy_heisenberg1D_two.symm
  have hpm := groundStateFunctional_psiSinglet_pauliMonomial
  have hsign (φ : PauliAlgebra 2 ≃⋆ₐ[ℂ] PauliAlgebra 2) (s : PauliAxis → ℤˣ) (hφ : ∀ p,
      φ (pauliMonomial p) = ((stringSign s p : ℤ) : ℂ) • pauliMonomial p) x : ℓ (φ x) = ℓ x :=
    singlet_inv_of_lin φ.toStarAlgHom.toAlgHom.toLinearMap (fun p ↦ by
      change ℓ (φ (pauliMonomial p)) = ℓ (pauliMonomial p)
      rw [hφ, map_smul, smul_eq_mul, hpm]; by_cases hp : p 0 = p 1
      · rw [stringSign_def, Fin.prod_univ_two, hp]; cases p 1 with | none => simp | some a =>
          rcases Int.units_eq_one_or (s a) with h | h <;> simp [h]
      · simp [hp]) x
  have hxy := hsign (signFlipXY 2) sXY (by simpa [modelSignSig_def] using signFlipXY_pauliMonomial)
  have hyz := hsign (signFlipYZ 2) sYZ (by simpa [modelSignSig_def] using signFlipYZ_pauliMonomial)
  have hzx := hsign (signFlipZX 2) sZX (by simpa [modelSignSig_def] using signFlipZX_pauliMonomial)
  have hη (p : PauliString 2) (hp : hamSignSig p ≠ (1, 1, 1)) : ℓ (pauliMonomial p) = 0 := by
    rw [hpm]; by_cases heq : p 0 = p 1
    · exfalso; apply hp; have hcnt (a : PauliAxis) : axisCount a p = if p 1 = some a then 2
        else 0 := by rw [axisCount_def, Finset.card_eq_sum_ones, Finset.sum_filter,
          Fin.sum_univ_two, heq]; split_ifs <;> rfl
      simp only [hamSignSig_def, hcnt]; refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> split_ifs <;> simp
    · simp [heq]
  have hrdm := posSemidef_rdmPosMatrix_of_isState 2 le_rfl hst
  have hsf : ℓ (staggeredStructureFactor 2) = 3 / 4 := by
    have h01 : ∑ a : PauliAxis, ℓ (sigma (0 : Fin 2) a * sigma 1 a) = -3 := by
      dsimp only [ℓ]; simp only [psiSinglet_pair_eq, ↓reduceIte, Finset.sum_const,
        Finset.card_univ, card_pauliAxis, nsmul_eq_mul]; norm_num
    have hdiag (i : Fin 2) : ∑ a : PauliAxis, ℓ (sigma i a * sigma i a) = 3 := by
      simp [sigma_sq, hst.map_one, card_pauliAxis]
    rw [staggeredStructureFactor_def, map_smul, Fin.sum_univ_two]; simp only [Fin.sum_univ_two,
      map_add, map_smul, map_sum, Fin.val_zero, Fin.val_one, smul_eq_mul, hdiag, h01,
      show ∑ a : PauliAxis, ℓ (sigma (1 : Fin 2) a * sigma 0 a) = -3 by
        simp_rw [sigma_mul_comm_of_ne (by decide : (1 : Fin 2) ≠ 0)]; exact h01]; norm_num
  refine ⟨norm_sq_psiSinglet, groundStateEnergy_heisenberg1D_two,
    groundStateFunctional_psiSinglet_heisenberg1D_two, hst, isMomentFeasible_of_isState hst,
    fun x ↦ ⟨hxy x, hyz x, hzx x⟩, ⟨hη, fun a x ↦ singlet_inv_of_lin (hamSignFlip a) (fun p ↦ by
      change ℓ (hamSignFlip a (pauliMonomial p)) = ℓ (pauliMonomial p)
      rw [hamSignFlip_pauliMonomial, map_smul, smul_eq_mul]; by_cases hp : p 0 = p 1
      · have hev : Even (axisCount a p) := by
          rw [axisCount_def, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two, hp]
          split_ifs <;> decide
        simp [hev.neg_one_pow]
      · simp [ℓ, hpm, hp]) x⟩,
    fun k x ↦ singlet_inv_of_lin (trans1D k).toStarAlgHom.toAlgHom.toLinearMap (fun p ↦ by
      change ℓ (trans1D k (pauliMonomial p)) = ℓ (pauliMonomial p); rw [trans1D_pauliMonomial,
        hpm, hpm]; fin_cases k <;> simp only [Fin.reduceFinMk, show (0 - 1 : Fin 2) = 1 by
        decide, show (1 - 1 : Fin 2) = 0 by decide, eq_comm] <;> split_ifs <;> simp_all) x,
    fun τ x ↦ singlet_inv_of_lin (permLinEquiv τ).toLinearMap (fun p ↦ by
      change ℓ (permLinEquiv τ (pauliMonomial p)) = ℓ (pauliMonomial p)
      rw [permLinEquiv_pauliMonomial, hpm, hpm, permPauliString_apply, permPauliString_apply]
      cases p 0 <;> cases p 1 <;> simp [(Equiv.injective τ).eq_iff]) x,
    fun x ↦ singlet_inv_of_lin (mirror1D 2).toStarAlgHom.toAlgHom.toLinearMap (fun p ↦ by
      change ℓ (mirror1D 2 (pauliMonomial p)) = ℓ (pauliMonomial p); rw [mirror1D_pauliMonomial,
        show (fun i : Fin 2 ↦ p (-i)) = p from funext fun i ↦ by fin_cases i <;> rfl]) x,
    singlet_zRot, ⟨hrdm, commute_rdmPosMatrix_totalMagZ_of_u1Invariant 2 le_rfl ℓ singlet_zRot,
      (posSemidef_rdmPosMatrix_iff_half_sectors_of_u1Invariant 2 le_rfl ℓ singlet_zRot hyz).mp
        hrdm⟩, ⟨groundState_commutator_eq_zero hH_sa hst hGS, groundState_dissipator_nonneg
      hH_sa hst hGS, fun _ u _ ↦ groundState_commutator_monomial_eq_zero hH_sa hst hGS u,
      groundState_posSemidef_dissipatorMatrix hH_sa hst hGS, fun B ↦
        (posSemidef_dissipatorMatrix_iff_forall_signSubbasis B (signFlipXY_heisenberg1D 2)
          (signFlipYZ_heisenberg1D 2) hxy hyz).mp
          (groundState_posSemidef_dissipatorMatrix hH_sa hst hGS B)⟩, ⟨by
      have h := psiSinglet_pair_eq .x .x; simp only [↓reduceIte] at h
      change ℓ (firstNeighborCorr 2) = _; rw [firstNeighborCorr_def, map_smul, h]; norm_num, hsf⟩⟩
end SingletWitness
end Papers.arxiv_2604_01555
