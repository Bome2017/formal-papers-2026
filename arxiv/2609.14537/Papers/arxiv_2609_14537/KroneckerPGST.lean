module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Addison Ballif, Christino Tamon, Gabriel
   Tucker, "Controlling quantum state transfer in rooted products", arXiv:2609.14537 (v1),
   https://arxiv.org/abs/2609.14537. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_14537.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Algebra.Module.ZLattice.DenseSubgroup

/-!
# Kronecker Approximation and PGST Characterization for `arxiv-2609.14537`

This module formalizes:
1. The continuous-time inhomogeneous Kronecker approximation theorem (Levitan & Zhikov),
   both for unrestricted real time and for arbitrarily large positive time.
2. The spectral characterization of pretty good state transfer (PGST) for arbitrary Hermitian
   matrices (Acuaviva et al., Theorem 5.2).
3. Scaling invariance lemmas (`isHermitian_smul_real`, `spectralProj_smul_real`,
   `spectrumFinset_smul_real`, `eigenvalueSupport_smul_real`, `hasQuarrel_smul_real`,
   `hasPGST_smul_real`) for Hermitian matrices under nonzero real scalar multiplication and
   canonical bridges between our Hermitian PGST/PST/strong-cospectrality predicates and the
   `SimpleGraph` predicates from `PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer`.

All results are proved under standard Lean axioms inside `namespace Papers.arxiv_2609_14537`.
-/

public section

open Filter Topology
open scoped Matrix

namespace Papers.arxiv_2609_14537

/-! ### 1. Continuous-Time Inhomogeneous Kronecker Approximation -/

section Kronecker

private lemma exists_dual_int_of_notMem_closed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : AddSubgroup E}
    (hG : IsClosed (G : Set E)) (hspan : Submodule.span ℝ (G : Set E) = ⊤)
    {x : E} (hx : x ∉ G) :
    ∃ f : Module.Dual ℝ E, (∀ g ∈ G, ∃ k : ℤ, f g = k) ∧ ∀ k : ℤ, f x ≠ k := by
  let V : Submodule ℝ E :=
    { carrier := {v | ∀ t : ℝ, t • v ∈ G}
      add_mem' := fun hv hw t ↦ by simpa [smul_add] using G.add_mem (hv t) (hw t)
      zero_mem' := fun t ↦ by simp
      smul_mem' := fun c v hv t ↦ by simpa [smul_smul] using hv (t * c) }
  have hVG : ∀ v ∈ V, v ∈ G := fun v hv ↦ by simpa using hv 1
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  let π := W.projectionOnto V hVW.symm
  have hsubV : ∀ y : E, y - (π y : E) ∈ V := fun y ↦ by
    rw [← Submodule.projectionOnto_apply_eq_zero_iff hVW.symm, map_sub,
      Submodule.projectionOnto_apply_left hVW.symm, sub_self]
  have hπ_mem : ∀ y : E, (π y : E) ∈ G ↔ y ∈ G := fun y ↦
    ⟨fun h ↦ by simpa using G.add_mem (hVG _ (hsubV y)) h,
     fun h ↦ by simpa using G.sub_mem h (hVG _ (hsubV y))⟩
  let L : Submodule ℤ W := G.toIntSubmodule.comap (W.subtype.restrictScalars ℤ)
  have hLmem : ∀ w : W, w ∈ L ↔ (w : E) ∈ G := fun _ ↦ by
    simp [L, ← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule]
  have : DiscreteTopology L := by
    have hL : IsClosed (L : Set W) := hG.preimage continuous_subtype_val
    refine AddSubgroup.discreteTopology_of_isClosed_of_forall_smul_mem
      (G := L.toAddSubgroup) hL fun w hw ↦ ?_
    exact Subtype.ext ((Submodule.disjoint_def.1 hVW.disjoint) _
      (fun t ↦ (hLmem _).1 (hw t)) w.2)
  have : IsZLattice ℝ L := by
    refine ⟨eq_top_iff.2 ?_⟩
    rw [← LinearMap.range_eq_top.2 (Submodule.projectionOnto_surjective hVW.symm),
      LinearMap.range_eq_map, ← hspan, Submodule.map_span]
    exact Submodule.span_mono (Set.image_subset_iff.2 fun g hg ↦
      (hLmem _).2 ((hπ_mem g).2 hg))
  let b := Module.Free.chooseBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ L
  have hπx : π x ∉ L := fun h ↦ hx ((hπ_mem x).1 ((hLmem _).1 h))
  have hex : ∃ i, ∀ k : ℤ, bR.repr (π x) i ≠ k := by
    by_contra hall
    push Not at hall
    choose c hc using hall
    have hmem : π x ∈ L := by
      rw [← bR.linearCombination_repr (π x), Finsupp.linearCombination_apply]
      refine L.sum_mem fun i _ ↦ ?_
      dsimp only
      rw [hc i, Int.cast_smul_eq_zsmul, b.ofZLatticeBasis_apply ℝ L i]
      exact L.smul_mem (c i) (b i).2
    exact hπx hmem
  obtain ⟨i, hi⟩ := hex
  refine ⟨(bR.coord i).comp π, fun g hg ↦ ?_, fun k ↦ hi k⟩
  refine ⟨b.repr ⟨π g, (hLmem _).2 ((hπ_mem g).2 hg)⟩ i, ?_⟩
  simpa [bR] using b.ofZLatticeBasis_repr_apply ℝ L ⟨π g, (hLmem _).2 ((hπ_mem g).2 hg)⟩ i

/-- Simultaneous Diophantine recurrence: given `R > 0` and `δ > 0`, there is `T ≥ R` with
`lam s * T` within `δ` of an integer multiple of `2π` for all `s`. -/
private lemma exists_large_homog_approx {ι : Type*} [Finite ι] (lam : ι → ℝ)
    (R : ℝ) (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ T : ℝ, R ≤ T ∧ ∀ s : ι, ∃ m : ℤ, |lam s * T - 2 * Real.pi * (m : ℝ)| < δ := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have h2pi : 0 < 2 * Real.pi := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.pi / δ)
  have hNreal : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos h2pi hδ) hN
  let a : ℕ → ι → ℝ := fun j s ↦ lam s * (j : ℝ) * R / (2 * Real.pi)
  let x : ℕ → ι → ℝ := fun j s ↦ Int.fract (a j s)
  let ψ : Fin (N ^ Fintype.card ι + 1) → (ι → Fin N) := fun j s ↦
    ⟨⌊(N : ℝ) * x j.1 s⌋₊,
      (Nat.floor_lt (mul_nonneg hNreal.le (Int.fract_nonneg _))).mpr
        (mul_lt_of_lt_one_right hNreal (Int.fract_lt_one _))⟩
  have hcard : Fintype.card (ι → Fin N) < Fintype.card (Fin (N ^ Fintype.card ι + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨j₁, j₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt ψ hcard
  suffices hstep : ∀ p q : Fin (N ^ Fintype.card ι + 1), p.1 < q.1 → ψ p = ψ q →
      ∃ T : ℝ, R ≤ T ∧ ∀ s : ι, ∃ m : ℤ, |lam s * T - 2 * Real.pi * (m : ℝ)| < δ by
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hstep j₁ j₂ hlt heq
    · exact hstep j₂ j₁ hlt heq.symm
  intro p q hpq hψ
  let T : ℝ := ((q.1 : ℝ) - (p.1 : ℝ)) * R
  have hdiff_ge : (1 : ℝ) ≤ (q.1 : ℝ) - (p.1 : ℝ) := by
    have : (p.1 : ℝ) + 1 ≤ (q.1 : ℝ) := by exact_mod_cast (show p.1 + 1 ≤ q.1 from hpq)
    linarith
  refine ⟨T, by nlinarith, fun s ↦ ⟨⌊a q.1 s⌋ - ⌊a p.1 s⌋, ?_⟩⟩
  have hfl : ⌊(N : ℝ) * x p.1 s⌋₊ = ⌊(N : ℝ) * x q.1 s⌋₊ := congr_arg Fin.val (congr_fun hψ s)
  have hp_lo := Nat.floor_le (mul_nonneg hNreal.le (Int.fract_nonneg (a p.1 s)))
  have hp_hi := Nat.lt_floor_add_one ((N : ℝ) * x p.1 s)
  have hq_lo : (⌊(N : ℝ) * x p.1 s⌋₊ : ℝ) ≤ (N : ℝ) * x q.1 s :=
    hfl ▸ Nat.floor_le (mul_nonneg hNreal.le (Int.fract_nonneg (a q.1 s)))
  have hq_hi : (N : ℝ) * x q.1 s < (⌊(N : ℝ) * x p.1 s⌋₊ : ℝ) + 1 :=
    hfl ▸ Nat.lt_floor_add_one ((N : ℝ) * x q.1 s)
  have habsN : |(N : ℝ) * (x q.1 s - x p.1 s)| < 1 := by
    rw [mul_sub, abs_lt]; exact ⟨by linarith, by linarith⟩
  have habs_x : |x q.1 s - x p.1 s| < 1 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos hNreal] at habsN
    rw [lt_div_iff₀ hNreal]; linarith
  have hident : lam s * T - 2 * Real.pi * ((⌊a q.1 s⌋ - ⌊a p.1 s⌋ : ℤ) : ℝ) =
      2 * Real.pi * (x q.1 s - x p.1 s) := by
    have haq : 2 * Real.pi * a q.1 s = lam s * (q.1 : ℝ) * R := by simp only [a]; field_simp
    have hap : 2 * Real.pi * a p.1 s = lam s * (p.1 : ℝ) * R := by simp only [a]; field_simp
    simp only [x, Int.fract, Int.cast_sub, T]; linarith
  rw [hident, abs_mul, abs_of_pos h2pi]
  have hbound : 2 * Real.pi / (N : ℝ) < δ :=
    (div_lt_iff₀ hNreal).mpr (by linarith [(div_lt_iff₀ hδ).mp hN])
  calc
    2 * Real.pi * |x q.1 s - x p.1 s| < 2 * Real.pi * (1 / (N : ℝ)) :=
      mul_lt_mul_of_pos_left habs_x h2pi
    _ = 2 * Real.pi / (N : ℝ) := by ring
    _ < δ := hbound

/-- If a real approximation exists for every `ε > 0`, then arbitrarily large solutions `τ > M`
exist for every `ε > 0`. -/
theorem exists_pos_approx_of_forall_approx {ι : Type*} [Finite ι]
    (lam theta : ι → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, ∀ s : ι, ∃ k : ℤ,
      |lam s * τ - theta s - 2 * Real.pi * (k : ℝ)| < ε)
    (M : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ τ : ℝ, M < τ ∧ ∀ s : ι, ∃ k : ℤ,
      |lam s * τ - theta s - 2 * Real.pi * (k : ℝ)| < ε := by
  obtain ⟨τ₀, hτ₀⟩ := h (ε / 2) (half_pos hε)
  let R : ℝ := max 1 (M - τ₀ + 1)
  obtain ⟨T, hRT, hT⟩ := exists_large_homog_approx lam R
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (ε / 2) (half_pos hε)
  refine ⟨τ₀ + T, by linarith [le_max_right (1 : ℝ) (M - τ₀ + 1)], fun s ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hτ₀ s
  obtain ⟨m, hm⟩ := hT s
  refine ⟨k₀ + m, ?_⟩
  have hsplit : lam s * (τ₀ + T) - theta s - 2 * Real.pi * ((k₀ + m : ℤ) : ℝ) =
      (lam s * τ₀ - theta s - 2 * Real.pi * (k₀ : ℝ)) +
        (lam s * T - 2 * Real.pi * (m : ℝ)) := by push_cast; ring
  rw [hsplit]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

/-- Continuous-time inhomogeneous Kronecker approximation theorem for unrestricted real time
`τ ∈ ℝ`. -/
theorem kronecker_approximation_continuous_real {ι : Type*} [Fintype ι]
    (lam theta : ι → ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, ∀ s : ι, ∃ k : ℤ,
      |lam s * τ - theta s - 2 * Real.pi * (k : ℝ)| < ε) ↔
    (∀ l : ι → ℤ, (∑ s : ι, (l s : ℝ) * lam s = 0) →
      ∃ m : ℤ, ∑ s : ι, (l s : ℝ) * theta s = 2 * Real.pi * (m : ℝ)) := by
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := h2pi_pos.ne'
  constructor
  · intro happrox l hrel
    set S : ℝ := ∑ s : ι, (l s : ℝ) * theta s
    have hmem : S / (2 * Real.pi) ∈ closure (Set.range ((↑) : ℤ → ℝ)) := by
      rw [Metric.mem_closure_iff]
      intro δ hδ
      set L : ℝ := ∑ s : ι, |(l s : ℝ)|
      have hL_nonneg : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      set ε : ℝ := δ * (2 * Real.pi) / (L + 1)
      have hε : 0 < ε := div_pos (mul_pos hδ h2pi_pos) (by linarith)
      obtain ⟨τ, hτ⟩ := happrox ε hε
      choose k hk using hτ
      set m : ℤ := -(∑ s : ι, l s * k s)
      refine ⟨(m : ℝ), ⟨m, rfl⟩, ?_⟩
      rw [Real.dist_eq]
      have hnum : S - 2 * Real.pi * (m : ℝ) =
          -(∑ s : ι, (l s : ℝ) * (lam s * τ - theta s - 2 * Real.pi * (k s : ℝ))) := by
        have hrel' : ∑ s : ι, (l s : ℝ) * (lam s * τ) = 0 := by
          calc
            ∑ s : ι, (l s : ℝ) * (lam s * τ) = (∑ s : ι, (l s : ℝ) * lam s) * τ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = 0 := by rw [hrel, zero_mul]
        have hm_eq : 2 * Real.pi * (m : ℝ) =
            -(∑ s : ι, (l s : ℝ) * (2 * Real.pi * (k s : ℝ))) := by
          simp only [m, Int.cast_neg, Int.cast_sum, Int.cast_mul, mul_neg, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hm_eq, sub_neg_eq_add, ← Finset.sum_neg_distrib]
        simp only [S, ← Finset.sum_add_distrib]
        rw [← sub_zero (∑ s : ι, _), ← hrel', ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      have hdiv : S / (2 * Real.pi) - (m : ℝ) = (S - 2 * Real.pi * (m : ℝ)) / (2 * Real.pi) := by
        field_simp
      rw [hdiv, abs_div, abs_of_pos h2pi_pos, hnum, abs_neg, div_lt_iff₀ h2pi_pos]
      have hsum_le : |∑ s : ι, (l s : ℝ) * (lam s * τ - theta s - 2 * Real.pi * (k s : ℝ))| ≤
          L * ε := by
        calc
          |∑ s : ι, (l s : ℝ) * (lam s * τ - theta s - 2 * Real.pi * (k s : ℝ))|
            ≤ ∑ s : ι, |(l s : ℝ) * (lam s * τ - theta s - 2 * Real.pi * (k s : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ s : ι, |(l s : ℝ)| * |lam s * τ - theta s - 2 * Real.pi * (k s : ℝ)| :=
              Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
          _ ≤ ∑ s : ι, |(l s : ℝ)| * ε :=
              Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hk s).le (abs_nonneg _)
          _ = L * ε := (Finset.sum_mul _ _ _).symm
      have hlt : L * ε < δ * (2 * Real.pi) := by
        simp only [ε]
        rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < L + 1)]
        nlinarith [mul_pos hδ h2pi_pos]
      exact lt_of_le_of_lt hsum_le hlt
    rw [Real.isClosed_range_intCast.closure_eq] at hmem
    obtain ⟨m, hm⟩ := hmem
    exact ⟨m, by have := (div_eq_iff h2pi_ne).mp hm.symm; linarith⟩
  · classical
    intro hcond
    let H : AddSubgroup (ι → ℝ) :=
      { carrier := {v | ∃ (t : ℝ) (k : ι → ℤ), v = fun s ↦ t * lam s - 2 * Real.pi * (k s : ℝ)}
        zero_mem' := ⟨0, 0, by ext s; simp⟩
        add_mem' := by
          rintro _ _ ⟨t₁, k₁, rfl⟩ ⟨t₂, k₂, rfl⟩
          exact ⟨t₁ + t₂, k₁ + k₂, by ext s; simp only [Pi.add_apply, Int.cast_add]; ring⟩
        neg_mem' := by
          rintro _ ⟨t, k, rfl⟩
          exact ⟨-t, -k, by ext s; simp only [Pi.neg_apply, Int.cast_neg]; ring⟩ }
    let G : AddSubgroup (ι → ℝ) := H.topologicalClosure
    have hsingle : ∀ s : ι, Pi.single s (2 * Real.pi) ∈ G := fun s ↦
      H.le_topologicalClosure ⟨0, Pi.single s (-1), by
        ext u; by_cases hu : u = s
        · subst hu; simp
        · simp [Pi.single_eq_of_ne hu]⟩
    have hv_decomp : ∀ v : ι → ℝ,
        v = ∑ s : ι, (v s / (2 * Real.pi)) • Pi.single s (2 * Real.pi) := fun v ↦ by
      ext u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single u]
      · simp [div_mul_cancel₀ _ h2pi_ne]
      · intro s _ hsu; simp [Pi.single_eq_of_ne (Ne.symm hsu)]
      · intro hu; exact absurd (Finset.mem_univ u) hu
    have hspan : Submodule.span ℝ (G : Set (ι → ℝ)) = ⊤ := eq_top_iff.2 fun v _ ↦ by
      rw [hv_decomp v]
      exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span (hsingle s))
    have hthetaG : theta ∈ G := by
      by_contra hnot
      obtain ⟨f, hfG, hftheta⟩ :=
        exists_dual_int_of_notMem_closed H.isClosed_topologicalClosure hspan hnot
      choose l hl using fun s : ι ↦ hfG _ (hsingle s)
      have hf_eq : ∀ v : ι → ℝ, 2 * Real.pi * f v = ∑ s : ι, (l s : ℝ) * v s := fun v ↦ by
        conv_lhs => rw [hv_decomp v]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_smul, smul_eq_mul, hl s]; field_simp
      have hflam : f lam = 0 := by
        by_contra hne
        obtain ⟨k, hk⟩ := hfG _ (H.le_topologicalClosure
          ⟨(2 * f lam)⁻¹, 0, by ext s; simp⟩ : ((2 * f lam)⁻¹ • lam : ι → ℝ) ∈ G)
        rw [map_smul, smul_eq_mul] at hk
        have h12 : (k : ℝ) = 1 / 2 := by rw [← hk]; field_simp
        have h2k : (2 * k : ℝ) = 1 := by linarith
        exact absurd (by exact_mod_cast h2k : 2 * k = 1) (by omega)
      obtain ⟨m, hm⟩ := hcond l (by rw [← hf_eq lam, hflam, mul_zero])
      exact hftheta m (mul_left_cancel₀ h2pi_ne ((hf_eq theta).trans hm))
    intro ε hε
    have hcl : theta ∈ closure (H : Set (ι → ℝ)) := by rwa [← AddSubgroup.topologicalClosure_coe]
    obtain ⟨v, ⟨τ, k, rfl⟩, hvdist⟩ := Metric.mem_closure_iff.mp hcl ε hε
    refine ⟨τ, fun s ↦ ⟨k s, ?_⟩⟩
    have hs : dist (theta s) (τ * lam s - 2 * Real.pi * (k s : ℝ)) < ε :=
      lt_of_le_of_lt
        (dist_le_pi_dist theta (fun u ↦ τ * lam u - 2 * Real.pi * (k u : ℝ)) s) hvdist
    rw [Real.dist_eq, abs_sub_comm] at hs
    rwa [show lam s * τ - theta s - 2 * Real.pi * (k s : ℝ) =
      τ * lam s - 2 * Real.pi * (k s : ℝ) - theta s by ring]

/-- Continuous-time inhomogeneous Kronecker approximation theorem: arbitrarily close positive-time
simultaneous approximations exist if and only if every integer linear relation among `lam` forces
the same combination of `theta` to be an integer multiple of `2π`. -/
theorem kronecker_approximation_continuous {ι : Type*} [Fintype ι]
    (lam theta : ι → ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧ ∀ s : ι, ∃ k : ℤ,
      |lam s * τ - theta s - 2 * Real.pi * (k : ℝ)| < ε) ↔
    (∀ l : ι → ℤ, (∑ s : ι, (l s : ℝ) * lam s = 0) →
      ∃ m : ℤ, ∑ s : ι, (l s : ℝ) * theta s = 2 * Real.pi * (m : ℝ)) := by
  constructor
  · intro h
    exact (kronecker_approximation_continuous_real lam theta).mp fun ε hε ↦ by
      obtain ⟨τ, _, hτ⟩ := h ε hε; exact ⟨τ, hτ⟩
  · intro hcond ε hε
    exact exists_pos_approx_of_forall_approx lam theta
      ((kronecker_approximation_continuous_real lam theta).mpr hcond) 0 ε hε

end Kronecker

/-! ### 2. Spectral Characterization of PGST -/

section PGSTCharacterization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral projection commutes with and diagonalizes the quantum walk:
`E_μ U_A(t) = exp(-i t μ) E_μ`. -/
theorem spectralProj_mul_quantumWalk {A : Matrix V V ℂ} (hA : A.IsHermitian) (μ : ℝ) (t : ℝ) :
    spectralProj hA μ * quantumWalk A t =
      Complex.exp (-Complex.I * (t : ℂ) * (μ : ℂ)) • spectralProj hA μ := by
  rw [quantumWalk_eq_sum_spectralProj hA t, Matrix.mul_sum]
  by_cases hμ : μ ∈ spectrumFinset hA
  · rw [Finset.sum_eq_single μ]
    · rw [Matrix.mul_smul, spectralProj_mul_self]
    · intro ν _ hne; rw [Matrix.mul_smul, spectralProj_mul_of_ne hA (Ne.symm hne), smul_zero]
    · intro hnot; exact absurd hμ hnot
  · rw [spectralProj_eq_zero_of_notMem hA hμ, smul_zero]
    exact Finset.sum_eq_zero fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.zero_mul, smul_zero]

private lemma exp_I_mul_arg_eq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (Complex.I * (z.arg : ℂ)) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz, Complex.ofReal_one, one_mul, mul_comm] at h; exact h

/-- Characterization of pretty good state transfer for any Hermitian matrix `A`: PGST holds
between `a` and `b` if and only if `a` and `b` are strongly cospectral with some quarrel `q` and
there exists a phase `δ` satisfying the Kronecker condition on the eigenvalue support of `a`. -/
theorem hasPGST_iff_stronglyCospectral_and_kronecker {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (a b : V) :
    HasPGST hA a b ↔
      ∃ q : ℝ → ℝ, HasQuarrel hA a b q ∧
        ∃ δ : ℝ, ∀ l : ℝ → ℤ,
          (∑ μ ∈ eigenvalueSupport hA a, (l μ : ℝ) * μ = 0) →
          ∃ m : ℤ,
            ∑ μ ∈ eigenvalueSupport hA a, (l μ : ℝ) * (q μ + δ) = 2 * Real.pi * (m : ℝ) := by
  rw [hasPGST_def]
  constructor
  · intro hpgst
    choose t _ htnorm using fun n : ℕ ↦ hpgst (1 / ((n : ℝ) + 1)) (by positivity)
    have hmem : ∀ n : ℕ, quantumWalk A (t n) b a ∈ Metric.closedBall (0 : ℂ) 1 := fun n ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]; exact norm_quantumWalk_apply_le_one hA (t n) b a
    obtain ⟨γ, _, φ, hφ, hγlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq hmem
    let s : ℕ → ℝ := fun n ↦ t (φ n)
    have hnorm_lim : Tendsto (fun n ↦ ‖quantumWalk A (s n) b a‖) atTop (𝓝 ‖γ‖) := hγlim.norm
    have hγnorm : ‖γ‖ = 1 := by
      have hle : ‖γ‖ ≤ 1 := le_of_tendsto hnorm_lim
        (Eventually.of_forall fun n ↦ norm_quantumWalk_apply_le_one hA _ b a)
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      rw [sub_zero] at h1
      have hge := le_of_tendsto_of_tendsto h1 hnorm_lim (Eventually.of_forall fun n ↦ htnorm (φ n))
      linarith
    have hγne : γ ≠ 0 := fun h0 ↦ by simp [h0] at hγnorm
    have hvec_lim :
        Tendsto (fun n ↦ quantumWalk A (s n) *ᵥ Pi.single a 1) atTop
          (𝓝 (γ • Pi.single b (1 : ℂ))) := by
      rw [tendsto_pi_nhds]; intro w
      by_cases hwb : w = b
      · subst hwb
        have hγlim' : Tendsto (fun n ↦ quantumWalk A (s n) w a) atTop (𝓝 γ) := hγlim
        simpa [Matrix.mulVec_single_one] using hγlim'
      · have hsq_le : ∀ n : ℕ, ‖quantumWalk A (s n) w a‖ ^ 2 ≤
            1 - ‖quantumWalk A (s n) b a‖ ^ 2 := fun n ↦ by
          have hsum := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({w, b}))
            (fun u _ _ ↦ sq_nonneg ‖quantumWalk A (s n) u a‖)
          rw [Finset.sum_pair hwb, sum_norm_sq_quantumWalk_col_eq_one hA (s n) a] at hsum
          linarith
        have hsq_lim : Tendsto (fun n ↦ ‖quantumWalk A (s n) w a‖ ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n ↦ (1 : ℝ) - ‖quantumWalk A (s n) b a‖ ^ 2) atTop
              (𝓝 (1 - ‖γ‖ ^ 2)) := tendsto_const_nhds.sub (hnorm_lim.pow 2)
          rw [hγnorm, one_pow, sub_self] at h1
          exact squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le h1
        have hnorm0 : Tendsto (fun n ↦ ‖quantumWalk A (s n) w a‖) atTop (𝓝 0) := by
          simpa [Real.sqrt_sq (norm_nonneg _)] using hsq_lim.sqrt
        simpa [Matrix.mulVec_single_one, Pi.single_eq_of_ne hwb] using
          tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
    have hproj_lim : ∀ μ : ℝ,
        Tendsto
          (fun n ↦ Complex.exp (-Complex.I * (s n : ℂ) * (μ : ℂ)) •
            (spectralProj hA μ *ᵥ Pi.single a 1))
          atTop (𝓝 (γ • (spectralProj hA μ *ᵥ Pi.single b 1))) := fun μ ↦ by
      have hcont : Continuous (fun v : V → ℂ ↦ spectralProj hA μ *ᵥ v) :=
        LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin (spectralProj hA μ))
      have h1 := (hcont.tendsto _).comp hvec_lim
      rw [Matrix.mulVec_smul] at h1
      refine h1.congr fun n ↦ ?_
      simp only [Function.comp_def]
      rw [Matrix.mulVec_mulVec, spectralProj_mul_quantumWalk hA μ (s n), Matrix.smul_mulVec]
    let ζ : ℝ → ℂ := fun μ ↦ γ * spectralProj hA μ a b / spectralProj hA μ a a
    have hζ_lim : ∀ μ ∈ eigenvalueSupport hA a,
        Tendsto (fun n ↦ Complex.exp (-Complex.I * (s n : ℂ) * (μ : ℂ))) atTop (𝓝 (ζ μ)) := by
      intro μ hμ
      have haa := (mem_eigenvalueSupport_iff_diag_ne_zero hA a μ).mp hμ
      have hcoord := (tendsto_pi_nhds.mp (hproj_lim μ) a).div_const (spectralProj hA μ a a)
      simpa [ζ, Matrix.mulVec_single_one, mul_div_cancel_right₀ _ haa] using hcoord
    have hζ_norm : ∀ μ ∈ eigenvalueSupport hA a, ‖ζ μ‖ = 1 := fun μ hμ ↦ by
      have h1 := (hζ_lim μ hμ).norm
      have hconst : (fun n ↦ ‖Complex.exp (-Complex.I * (s n : ℂ) * (μ : ℂ))‖) = fun _ ↦ 1 :=
        funext fun n ↦ by
          have : -Complex.I * (s n : ℂ) * (μ : ℂ) = (((-(s n * μ) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hconst] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    let q : ℝ → ℝ := fun μ ↦ (γ * (ζ μ)⁻¹).arg
    have hq_exp : ∀ μ ∈ eigenvalueSupport hA a,
        Complex.exp (Complex.I * (q μ : ℂ)) = γ * (ζ μ)⁻¹ := fun μ hμ ↦
      exp_I_mul_arg_eq_of_norm_eq_one (by rw [norm_mul, norm_inv, hγnorm, hζ_norm μ hμ]; norm_num)
    have hquarrel : HasQuarrel hA a b q := by
      rw [hasQuarrel_def]; intro μ
      by_cases hμ : μ ∈ eigenvalueSupport hA a
      · have heq := tendsto_nhds_unique
          ((hζ_lim μ hμ).smul_const (spectralProj hA μ *ᵥ Pi.single a 1)) (hproj_lim μ)
        have hζne : ζ μ ≠ 0 := fun h0 ↦ by have := hζ_norm μ hμ; simp [h0] at this
        have h2 := congr_arg ((ζ μ)⁻¹ • ·) heq
        rwa [smul_smul, inv_mul_cancel₀ hζne, one_smul, smul_smul, mul_comm (ζ μ)⁻¹,
          ← hq_exp μ hμ] at h2
      · have ha0 : spectralProj hA μ *ᵥ Pi.single a 1 = 0 :=
          not_not.mp ((mem_eigenvalueSupport_iff hA a μ).not.mp hμ)
        have hlim0 := hproj_lim μ
        simp only [ha0, smul_zero] at hlim0
        have hb0 : spectralProj hA μ *ᵥ Pi.single b 1 = 0 :=
          (smul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim0).symm).resolve_left hγne
        rw [ha0, hb0, smul_zero]
    let δ : ℝ := -γ.arg
    have hγ_exp : γ = Complex.exp (-Complex.I * (δ : ℂ)) := by
      rw [← exp_I_mul_arg_eq_of_norm_eq_one hγnorm]
      congr 1; simp only [δ, Complex.ofReal_neg]; ring
    have hζ_exp : ∀ μ ∈ eigenvalueSupport hA a,
        ζ μ = Complex.exp (-Complex.I * ((q μ + δ : ℝ) : ℂ)) := fun μ hμ ↦ by
      have h1 := hq_exp μ hμ
      rw [hγ_exp] at h1
      have h2 : ζ μ = Complex.exp (-Complex.I * (δ : ℂ)) *
          (Complex.exp (Complex.I * (q μ : ℂ)))⁻¹ := by
        rw [h1, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]
      rw [h2, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    refine ⟨q, hquarrel, δ, fun l hrel ↦ ?_⟩
    have hprod_one : ∀ n : ℕ,
        ∏ μ ∈ eigenvalueSupport hA a,
          (Complex.exp (-Complex.I * (s n : ℂ) * (μ : ℂ))) ^ (l μ) = 1 := fun n ↦ by
      rw [show (∏ μ ∈ eigenvalueSupport hA a,
          (Complex.exp (-Complex.I * (s n : ℂ) * (μ : ℂ))) ^ (l μ)) =
          Complex.exp (∑ μ ∈ eigenvalueSupport hA a,
            (l μ : ℂ) * (-Complex.I * (s n : ℂ) * (μ : ℂ))) by
        rw [Complex.exp_sum]
        exact Finset.prod_congr rfl fun μ _ ↦ (Complex.exp_int_mul _ _).symm]
      have hsum : ∑ μ ∈ eigenvalueSupport hA a, (l μ : ℂ) * (-Complex.I * (s n : ℂ) * (μ : ℂ)) =
          (-Complex.I * (s n : ℂ)) * ((∑ μ ∈ eigenvalueSupport hA a, (l μ : ℝ) * μ : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ by push_cast; ring
      rw [hsum, hrel, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hprod_lim :
        Tendsto (fun n ↦ ∏ μ ∈ eigenvalueSupport hA a,
            (Complex.exp (-Complex.I * (s n : ℂ) * (μ : ℂ))) ^ (l μ))
          atTop (𝓝 (∏ μ ∈ eigenvalueSupport hA a, (ζ μ) ^ (l μ))) := by
      refine tendsto_finsetProd _ fun μ hμ ↦ ?_
      have hζne : ζ μ ≠ 0 := fun h0 ↦ by have := hζ_norm μ hμ; simp [h0] at this
      exact (continuousAt_zpow₀ (ζ μ) (l μ) (Or.inl hζne)).tendsto.comp (hζ_lim μ hμ)
    have hprod_eq_one : ∏ μ ∈ eigenvalueSupport hA a, (ζ μ) ^ (l μ) = 1 :=
      tendsto_nhds_unique hprod_lim (by simpa only [hprod_one] using tendsto_const_nhds)
    have hexp_eq_one :
        Complex.exp (-Complex.I *
          ((∑ μ ∈ eigenvalueSupport hA a, (l μ : ℝ) * (q μ + δ) : ℝ) : ℂ)) = 1 := by
      rw [← hprod_eq_one,
        show (∏ μ ∈ eigenvalueSupport hA a, (ζ μ) ^ (l μ)) =
          Complex.exp (∑ μ ∈ eigenvalueSupport hA a,
            (l μ : ℂ) * (-Complex.I * ((q μ + δ : ℝ) : ℂ))) by
          rw [Complex.exp_sum]
          exact Finset.prod_congr rfl fun μ hμ ↦ by rw [hζ_exp μ hμ, ← Complex.exp_int_mul]]
      congr 1; rw [Complex.ofReal_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ ↦ by push_cast; ring
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_eq_one
    refine ⟨-m, Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) ?_)⟩
    rw [hm]; push_cast; ring
  · rintro ⟨q, hq, δ, hkron⟩ ε hε
    have hcos_nhds : {x : ℝ | 1 - ε < Real.cos x} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_const Real.continuous_cos).mem_nhds (by simp [Real.cos_zero, hε])
    obtain ⟨η, hη, hη_cos⟩ := Metric.mem_nhds_iff.mp hcos_nhds
    have hkron_sub :
        ∀ l : eigenvalueSupport hA a → ℤ,
          (∑ s : eigenvalueSupport hA a, (l s : ℝ) * s.1 = 0) →
          ∃ m : ℤ, ∑ s : eigenvalueSupport hA a, (l s : ℝ) * (q s.1 + δ) =
            2 * Real.pi * (m : ℝ) := by
      intro l hrel
      let l' : ℝ → ℤ := fun μ ↦ if h : μ ∈ eigenvalueSupport hA a then l ⟨μ, h⟩ else 0
      obtain ⟨m, hm⟩ := hkron l' (by
        rw [← Finset.sum_attach (eigenvalueSupport hA a)]
        simpa [l', Finset.sum_coe_sort] using hrel)
      refine ⟨m, ?_⟩
      rw [← Finset.sum_attach (eigenvalueSupport hA a)] at hm
      simpa [l', Finset.sum_coe_sort] using hm
    obtain ⟨τ, hτpos, hτ⟩ :=
      (kronecker_approximation_continuous (fun s : eigenvalueSupport hA a ↦ s.1)
        (fun s : eigenvalueSupport hA a ↦ q s.1 + δ)).mpr hkron_sub η hη
    refine ⟨τ, hτpos, ?_⟩
    have hre_eq :
        (Complex.exp (Complex.I * (δ : ℂ)) * quantumWalk A τ b a).re =
          ∑ μ ∈ eigenvalueSupport hA a,
            Real.cos (q μ + δ - μ * τ) * (spectralProj hA μ b b).re := by
      rw [quantumWalk_apply_eq_sum_eigenvalueSupport hA τ b a, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [hq.spectralProj_apply_eq μ]
      have hdiag : spectralProj hA μ b b = ((spectralProj hA μ b b).re : ℂ) :=
        Complex.ext rfl (by simp [spectralProj_diag_im_eq_zero hA μ b])
      have hexp_mul :
          Complex.exp (Complex.I * (δ : ℂ)) *
            (Complex.exp (-Complex.I * (τ : ℂ) * (μ : ℂ)) *
              (Complex.exp (Complex.I * (q μ : ℂ)) * spectralProj hA μ b b)) =
          Complex.exp (((q μ + δ - μ * τ : ℝ) : ℂ) * Complex.I) *
            ((spectralProj hA μ b b).re : ℂ) := by
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, hdiag]
        congr 2; push_cast; ring
      rw [hexp_mul, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    have hsum_one : ∑ μ ∈ eigenvalueSupport hA a, (spectralProj hA μ b b).re = 1 := by
      have hcospec : ∀ μ, spectralProj hA μ b b = spectralProj hA μ a a := fun μ ↦
        ((areCospectral_def hA a b).mp hq.areCospectral μ).symm
      simp_rw [hcospec]
      exact sum_spectralProj_eigenvalueSupport_diag hA a
    have hsum_ge :
        1 - ε ≤ ∑ μ ∈ eigenvalueSupport hA a,
          Real.cos (q μ + δ - μ * τ) * (spectralProj hA μ b b).re := by
      calc
        1 - ε = ∑ μ ∈ eigenvalueSupport hA a, (1 - ε) * (spectralProj hA μ b b).re := by
          rw [← Finset.mul_sum, hsum_one, mul_one]
        _ ≤ ∑ μ ∈ eigenvalueSupport hA a,
            Real.cos (q μ + δ - μ * τ) * (spectralProj hA μ b b).re := by
          refine Finset.sum_le_sum fun μ hμ ↦ ?_
          obtain ⟨k, hk⟩ := hτ ⟨μ, hμ⟩
          set r : ℝ := μ * τ - (q μ + δ) - 2 * Real.pi * (k : ℝ)
          have hcos_r : 1 - ε ≤ Real.cos r :=
            (hη_cos (by simpa [Metric.mem_ball, Real.dist_eq, r] using hk)).le
          have hcos_eq : Real.cos (q μ + δ - μ * τ) = Real.cos r := by
            have h1 : q μ + δ - μ * τ = -(r + (k : ℝ) * (2 * Real.pi)) := by simp only [r]; ring
            rw [h1, Real.cos_neg, Real.cos_add_int_mul_two_pi]
          rw [hcos_eq]
          exact mul_le_mul_of_nonneg_right hcos_r (spectralProj_diag_re_nonneg hA μ b)
    calc
      1 - ε ≤ (Complex.exp (Complex.I * (δ : ℂ)) * quantumWalk A τ b a).re := hre_eq ▸ hsum_ge
      _ ≤ ‖Complex.exp (Complex.I * (δ : ℂ)) * quantumWalk A τ b a‖ := Complex.re_le_norm _
      _ = ‖quantumWalk A τ b a‖ := by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]

end PGSTCharacterization

/-! ### 3. Real Scaling Invariance and `SimpleGraph` Bridges -/

section ScalingAndBridges

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- Real scalar multiples of Hermitian matrices are Hermitian. -/
theorem isHermitian_smul_real {A : Matrix V V ℂ} (hA : A.IsHermitian) (α : ℝ) :
    ((α : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq]; simp

/-- Scaling invariance of spectral projections under nonzero real scalar multiplication. -/
theorem spectralProj_smul_real {A : Matrix V V ℂ} (hA : A.IsHermitian) {α : ℝ} (hα : α ≠ 0)
    (hαA : ((α : ℂ) • A).IsHermitian) (μ : ℝ) :
    spectralProj hαA (α * μ) = spectralProj hA μ := by
  symm
  refine spectralProj_eq_of_eigenspace hαA (α * μ) (spectralProj_isHermitian hA μ) ?_ ?_
  · rw [Matrix.smul_mul, mul_spectralProj hA μ, smul_smul]; push_cast; rfl
  · intro v hv
    refine (spectralProj_mulVec_eq_self_iff hA μ v).mpr ?_
    have h1 : (α : ℂ) • (A *ᵥ v) = (α : ℂ) • ((μ : ℂ) • v) := by
      rw [← Matrix.smul_mulVec, hv, Complex.ofReal_mul, smul_smul]
    exact smul_right_injective (V → ℂ) (Complex.ofReal_ne_zero.mpr hα) h1

private lemma mem_spectrumFinset_iff_spectralProj_ne_zero {A : Matrix V V ℂ} (hA : A.IsHermitian)
    (μ : ℝ) : μ ∈ spectrumFinset hA ↔ spectralProj hA μ ≠ 0 := by
  constructor
  · intro hμ h0
    obtain ⟨i, hi⟩ := (mem_spectrumFinset_iff hA).mp hμ
    have hfix := (spectralProj_mulVec_eq_self_iff hA μ _).mpr
      (hi ▸ hA.mulVec_eigenvectorBasis i)
    rw [h0, Matrix.zero_mulVec] at hfix
    have hnorm := hA.eigenvectorBasis.orthonormal.1 i
    have hvec0 : hA.eigenvectorBasis i = 0 := by ext u; exact congr_fun hfix.symm u
    rw [hvec0, norm_zero] at hnorm; norm_num at hnorm
  · intro hne; by_contra hnot; exact hne (spectralProj_eq_zero_of_notMem hA hnot)

/-- The spectrum of `α • A` (`α ≠ 0`) is the image of the spectrum of `A` under `μ ↦ α * μ`. -/
theorem spectrumFinset_smul_real {A : Matrix V V ℂ} (hA : A.IsHermitian) {α : ℝ} (hα : α ≠ 0)
    (hαA : ((α : ℂ) • A).IsHermitian) :
    spectrumFinset hαA = (spectrumFinset hA).image (α * ·) := by
  ext ν
  rw [Finset.mem_image, mem_spectrumFinset_iff_spectralProj_ne_zero]
  constructor
  · intro hne
    refine ⟨α⁻¹ * ν, ?_, mul_inv_cancel_left₀ hα ν⟩
    rw [mem_spectrumFinset_iff_spectralProj_ne_zero]
    rwa [← spectralProj_smul_real hA hα hαA (α⁻¹ * ν), mul_inv_cancel_left₀ hα ν]
  · rintro ⟨μ, hμ, rfl⟩
    rw [spectralProj_smul_real hA hα hαA μ]
    exact (mem_spectrumFinset_iff_spectralProj_ne_zero hA μ).mp hμ

/-- The eigenvalue support of `a` for `α • A` (`α ≠ 0`) is the `α`-scaled eigenvalue support. -/
theorem eigenvalueSupport_smul_real {A : Matrix V V ℂ} (hA : A.IsHermitian) {α : ℝ} (hα : α ≠ 0)
    (hαA : ((α : ℂ) • A).IsHermitian) (a : V) :
    eigenvalueSupport hαA a = (eigenvalueSupport hA a).image (α * ·) := by
  ext ν
  rw [Finset.mem_image, mem_eigenvalueSupport_iff]
  constructor
  · intro hne
    refine ⟨α⁻¹ * ν, ?_, mul_inv_cancel_left₀ hα ν⟩
    rw [mem_eigenvalueSupport_iff]
    rwa [← spectralProj_smul_real hA hα hαA (α⁻¹ * ν), mul_inv_cancel_left₀ hα ν]
  · rintro ⟨μ, hμ, rfl⟩
    rw [spectralProj_smul_real hA hα hαA μ]
    exact (mem_eigenvalueSupport_iff hA a μ).mp hμ

/-- Quarrels scale by precomposition under nonzero real scalar multiplication of `A`. -/
theorem hasQuarrel_smul_real {A : Matrix V V ℂ} (hA : A.IsHermitian) {α : ℝ} (hα : α ≠ 0)
    (hαA : ((α : ℂ) • A).IsHermitian) (a b : V) (q : ℝ → ℝ) :
    HasQuarrel hαA a b q ↔ HasQuarrel hA a b (fun μ ↦ q (α * μ)) := by
  rw [hasQuarrel_def, hasQuarrel_def]
  constructor
  · intro hq μ; simpa only [spectralProj_smul_real hA hα hαA μ] using hq (α * μ)
  · intro hq ν
    have h := hq (α⁻¹ * ν)
    rwa [← spectralProj_smul_real hA hα hαA (α⁻¹ * ν), mul_inv_cancel_left₀ hα ν] at h

/-- PGST is invariant under nonzero real scalar multiplication of the Hamiltonian. -/
theorem hasPGST_smul_real {A : Matrix V V ℂ} (hA : A.IsHermitian) {α : ℝ} (hα : α ≠ 0)
    (hαA : ((α : ℂ) • A).IsHermitian) (a b : V) :
    HasPGST hαA a b ↔ HasPGST hA a b := by
  rw [hasPGST_iff_stronglyCospectral_and_kronecker hαA,
    hasPGST_iff_stronglyCospectral_and_kronecker hA]
  have hinj : Function.Injective (α * · : ℝ → ℝ) := mul_right_injective₀ hα
  constructor
  · rintro ⟨q, hq, δ, hkron⟩
    refine ⟨fun μ ↦ q (α * μ), (hasQuarrel_smul_real hA hα hαA a b q).mp hq, δ, fun l hrel ↦ ?_⟩
    let l' : ℝ → ℤ := fun ν ↦ l (α⁻¹ * ν)
    have hrel' : ∑ ν ∈ eigenvalueSupport hαA a, (l' ν : ℝ) * ν = 0 := by
      rw [eigenvalueSupport_smul_real hA hα hαA a, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
      calc
        ∑ μ ∈ eigenvalueSupport hA a, (l' (α * μ) : ℝ) * (α * μ)
          = α * ∑ μ ∈ eigenvalueSupport hA a, (l μ : ℝ) * μ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun μ _ ↦ by simp only [l', inv_mul_cancel_left₀ hα]; ring
        _ = 0 := by rw [hrel, mul_zero]
    obtain ⟨m, hm⟩ := hkron l' hrel'
    refine ⟨m, ?_⟩
    rw [eigenvalueSupport_smul_real hA hα hαA a, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hm
    simpa only [l', inv_mul_cancel_left₀ hα] using hm
  · rintro ⟨q, hq, δ, hkron⟩
    let q' : ℝ → ℝ := fun ν ↦ q (α⁻¹ * ν)
    have hq' : HasQuarrel hαA a b q' := by
      rw [hasQuarrel_smul_real hA hα hαA a b q']
      simpa only [q', inv_mul_cancel_left₀ hα] using hq
    refine ⟨q', hq', δ, fun l hrel ↦ ?_⟩
    let l' : ℝ → ℤ := fun μ ↦ l (α * μ)
    rw [eigenvalueSupport_smul_real hA hα hαA a, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)] at hrel
    have hrel' : ∑ μ ∈ eigenvalueSupport hA a, (l' μ : ℝ) * μ = 0 := by
      have hmul : α * ∑ μ ∈ eigenvalueSupport hA a, (l' μ : ℝ) * μ = 0 := by
        rw [Finset.mul_sum]; convert hrel using 2 with μ; simp only [l']; ring
      exact (mul_eq_zero.mp hmul).resolve_left hα
    obtain ⟨m, hm⟩ := hkron l' hrel'
    refine ⟨m, ?_⟩
    rw [eigenvalueSupport_smul_real hA hα hαA a, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
    simpa only [l', q', inv_mul_cancel_left₀ hα] using hm

/-- Bridge: our Hermitian `HasPGST` on `G.adjMatrix ℂ` agrees with
`SimpleGraph.HasPrettyGoodStateTransfer` for distinct vertices `a ≠ b`. -/
theorem hasPGST_simpleGraph_iff (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : a ≠ b) :
    HasPGST (isHermitian_simpleGraph_adjMatrix G) a b ↔ G.HasPrettyGoodStateTransfer a b := by
  rw [hasPGST_def, SimpleGraph.hasPrettyGoodStateTransfer_iff_forall_lt_norm]
  constructor
  · intro h
    refine ⟨hab, fun ε hε ↦ ?_⟩
    obtain ⟨τ, _, hτ⟩ := h (ε / 2) (half_pos hε)
    exact ⟨τ, by rw [← norm_quantumWalk_simpleGraph_apply G τ a b]; linarith⟩
  · rintro ⟨_, h⟩ ε hε
    let ε' : ℝ := min ε (1 / 2)
    obtain ⟨t, ht⟩ := h ε' (lt_min hε (by norm_num))
    have hnorm_pos : 0 < ‖G.quantumWalk t a b‖ := by linarith [min_le_right ε (1 / 2)]
    have htne : t ≠ 0 := fun h0 ↦ by
      subst h0
      rw [G.quantumWalk_zero, Matrix.one_apply_ne hab, norm_zero] at hnorm_pos
      exact lt_irrefl 0 hnorm_pos
    refine ⟨|t|, abs_pos.mpr htne, ?_⟩
    rw [norm_quantumWalk_simpleGraph_apply]
    have hnorm_eq : ‖G.quantumWalk |t| a b‖ = ‖G.quantumWalk t a b‖ := by
      rcases le_or_gt 0 t with hge | hlt
      · rw [abs_of_nonneg hge]
      · rw [abs_of_neg hlt]
        have h1 := congr_fun (congr_fun (G.quantumWalk_conjTranspose t) a) b
        rw [← h1, Matrix.conjTranspose_apply, Complex.star_def, RCLike.norm_conj,
          G.quantumWalk_apply_comm]
    rw [hnorm_eq]; linarith [min_le_left ε (1 / 2)]

/-- Bridge: our Hermitian `HasPST` on `G.adjMatrix ℂ` agrees with
`SimpleGraph.HasPerfectStateTransfer` for distinct vertices `a ≠ b`. -/
theorem hasPST_simpleGraph_iff (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (hab : a ≠ b) :
    HasPST (isHermitian_simpleGraph_adjMatrix G) a b ↔ G.HasPerfectStateTransfer a b := by
  rw [hasPST_def, SimpleGraph.hasPerfectStateTransfer_def]
  constructor
  · rintro ⟨τ, hτ, h1⟩
    exact ⟨τ, (G.hasPerfectStateTransferAt_iff_norm_eq_one a b τ).mpr
      ⟨hab, hτ, by rwa [← norm_quantumWalk_simpleGraph_apply G τ a b]⟩⟩
  · rintro ⟨τ, h⟩
    obtain ⟨_, hτ, h1⟩ := (G.hasPerfectStateTransferAt_iff_norm_eq_one a b τ).mp h
    exact ⟨τ, hτ, by rwa [norm_quantumWalk_simpleGraph_apply G τ a b]⟩

/-- Bridge: our Hermitian `AreStronglyCospectral` on `G.adjMatrix ℂ` agrees with
`SimpleGraph.AreStronglyCospectral`. -/
theorem areStronglyCospectral_simpleGraph_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (a b : V) :
    AreStronglyCospectral (isHermitian_simpleGraph_adjMatrix G) a b ↔
      G.AreStronglyCospectral a b := by
  rw [areStronglyCospectral_def, SimpleGraph.areStronglyCospectral_def]
  have hmulVec (μ : ℝ) (u w : V) :
      (spectralProj (isHermitian_simpleGraph_adjMatrix G) μ *ᵥ Pi.single u 1) w =
        ((G.spectralProj μ *ᵥ Pi.single u 1) w : ℂ) := by
    simp [spectralProj_simpleGraph_eq G μ]
  constructor
  · rintro ⟨q, hq⟩ μ
    rw [hasQuarrel_def] at hq
    by_cases hb0 : G.spectralProj μ *ᵥ Pi.single b 1 = 0
    · left; ext w
      have hw := congr_fun (hq μ) w
      rw [Pi.smul_apply, smul_eq_mul, hmulVec, hmulVec, hb0, Pi.zero_apply,
        Complex.ofReal_zero, mul_zero] at hw
      simpa [hb0] using Complex.ofReal_eq_zero.mp hw
    · obtain ⟨w, hwne⟩ : ∃ w : V, (G.spectralProj μ *ᵥ Pi.single b 1) w ≠ 0 := by
        by_contra h; push Not at h; exact hb0 (funext h)
      have hw := congr_fun (hq μ) w
      rw [Pi.smul_apply, smul_eq_mul, hmulVec, hmulVec] at hw
      have him : (Complex.exp (Complex.I * (q μ : ℂ))).im = 0 := by
        have h1 := congr_arg Complex.im hw
        simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero,
          zero_add] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_right hwne
      have hre_sq : (Complex.exp (Complex.I * (q μ : ℂ))).re ^ 2 = 1 := by
        have hnsq : Complex.normSq (Complex.exp (Complex.I * (q μ : ℂ))) = 1 := by
          rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_I_mul_ofReal, one_pow]
        rw [Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hnsq; exact hnsq
      rcases sq_eq_one_iff.mp hre_sq with hpos | hneg
      · left; ext u
        have hu := congr_fun (hq μ) u
        have hexp1 : Complex.exp (Complex.I * (q μ : ℂ)) = 1 :=
          Complex.ext (by simpa using hpos) (by simpa using him)
        rw [hexp1, one_smul, hmulVec, hmulVec] at hu; exact Complex.ofReal_injective hu
      · right; ext u
        have hu := congr_fun (hq μ) u
        have hexpm1 : Complex.exp (Complex.I * (q μ : ℂ)) = -1 :=
          Complex.ext (by simpa using hneg) (by simpa using him)
        rw [hexpm1, neg_one_smul, Pi.neg_apply, hmulVec, hmulVec, ← Complex.ofReal_neg] at hu
        exact Complex.ofReal_injective hu
  · intro h
    classical
    refine ⟨fun μ ↦ if G.spectralProj μ *ᵥ Pi.single a 1 = G.spectralProj μ *ᵥ Pi.single b 1
      then 0 else Real.pi, ?_⟩
    rw [hasQuarrel_def]; intro μ
    rcases h μ with hpos | hneg
    · ext w
      simp only [hpos, ↓reduceIte, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul,
        hmulVec]
    · ext w
      split_ifs with hpos
      · simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, hmulVec, hpos]
      · simp only [Pi.smul_apply, smul_eq_mul, hmulVec, hneg, Pi.neg_apply, Complex.ofReal_neg]
        rw [show Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 by
          rw [mul_comm, Complex.exp_pi_mul_I], neg_one_mul]

end ScalingAndBridges

end Papers.arxiv_2609_14537
