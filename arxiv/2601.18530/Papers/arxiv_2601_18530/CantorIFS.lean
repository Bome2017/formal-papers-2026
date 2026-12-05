module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aliasghar Sarizadeh, "Equicontinuity of the
   Hutchinson operator $F$ and sensitivity of $F_-$", arXiv:2601.18530,
   https://arxiv.org/abs/2601.18530. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18530.Defs
public import Mathlib.Topology.Instances.AddCircle.Real
import PaperLib.Dynamics.Circle.HomeomorphLift
import PaperLib.Dynamics.Circle.OrderCocycle

/-!
# Explicit Cantor-Minimal Symmetric Circle IFS and Expanding Homeomorphism (`arXiv:2601.18530`)

Constructs the explicit circle iterated function system used in the proof of Theorem A of
Sarizadeh (`arXiv:2601.18530`, Section 2):
- `cantorRealSet` and `cantorCircleSet`: the middle-third Cantor set $K \subseteq [1/4, 3/4]$ on
  `UnitAddCircle`, characterized as the self-similar attractor of $T_0(t) = (t + 1/2)/3$ and
  $T_1(t) = (t + 3/2)/3$;
- `plA` and `plB`: two piecewise-linear orientation-preserving circle homeomorphisms generating a
  symmetric 4-map Cantor-minimal IFS `cantorSymmIFS` (`{a, a⁻¹, b, b⁻¹}`) that leaves $K$
  invariant and acts transitively on all dyadic cylinder gaps;
- `plH`: a piecewise-linear North–South circle homeomorphism with repelling fixed point
  $1/4 \in K$, attracting fixed point $7/8 \in S^1 \setminus K$, and $K \subsetneq h(K)$
  (equivalently $h^{-1}(K) = T_0(K) \subsetneq K$);
- `theoremA_IFS`: the 5-generator circle IFS $\mathcal{F} = \{a, a^{-1}, b, b^{-1}, h\}$.
-/

public section

namespace Papers.arxiv_2601_18530

open TopologicalSpace Metric Filter Dynamics

noncomputable section

section CantorSet

/-- Left affine contraction $T_0(t) = (t + 1/2) / 3$ mapping $[1/4, 3/4]$ onto $[1/4, 5/12]$. -/
@[expose] def cantorT0 (t : ℝ) : ℝ := (t + 1 / 2) / 3

lemma cantorT0_def (t : ℝ) : cantorT0 t = (t + 1 / 2) / 3 := rfl

/-- Right affine contraction $T_1(t) = (t + 3/2) / 3$ mapping $[1/4, 3/4]$ onto $[7/12, 3/4]$. -/
@[expose] def cantorT1 (t : ℝ) : ℝ := (t + 3 / 2) / 3

lemma cantorT1_def (t : ℝ) : cantorT1 t = (t + 3 / 2) / 3 := rfl

lemma cantorT0_injective : Function.Injective cantorT0 := by
  intro x y h
  simp only [cantorT0] at h
  linarith

lemma cantorT1_injective : Function.Injective cantorT1 := by
  intro x y h
  simp only [cantorT1] at h
  linarith

lemma cantorT0_continuous : Continuous cantorT0 := by
  unfold cantorT0; fun_prop

lemma cantorT1_continuous : Continuous cantorT1 := by
  unfold cantorT1; fun_prop

lemma cantorT0_mapsTo_Icc :
    Set.MapsTo cantorT0 (Set.Icc (1 / 4) (3 / 4)) (Set.Icc (1 / 4) (3 / 4)) := by
  intro t ⟨h1, h2⟩
  simp only [cantorT0, Set.mem_Icc]
  constructor <;> linarith

lemma cantorT1_mapsTo_Icc :
    Set.MapsTo cantorT1 (Set.Icc (1 / 4) (3 / 4)) (Set.Icc (1 / 4) (3 / 4)) := by
  intro t ⟨h1, h2⟩
  simp only [cantorT1, Set.mem_Icc]
  constructor <;> linarith

/-- Level-`n` closed union of $2^n$ intervals approximating the middle-third Cantor set in
$[1/4, 3/4]$. -/
@[expose] def cantorApprox : ℕ → Set ℝ
  | 0 => Set.Icc (1 / 4) (3 / 4)
  | n + 1 => cantorT0 '' cantorApprox n ∪ cantorT1 '' cantorApprox n

lemma cantorApprox_zero : cantorApprox 0 = Set.Icc (1 / 4) (3 / 4) := rfl

lemma cantorApprox_succ (n : ℕ) :
    cantorApprox (n + 1) = cantorT0 '' cantorApprox n ∪ cantorT1 '' cantorApprox n := rfl

lemma cantorApprox_anti : Antitone cantorApprox := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero =>
      intro y hy
      simp only [cantorApprox, Set.mem_union, Set.mem_image] at hy ⊢
      rcases hy with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact cantorT0_mapsTo_Icc ht
      · exact cantorT1_mapsTo_Icc ht
  | succ n ih =>
      intro y hy
      simp only [cantorApprox, Set.mem_union, Set.mem_image] at hy ⊢
      rcases hy with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · exact Or.inl ⟨t, ih ht, rfl⟩
      · exact Or.inr ⟨t, ih ht, rfl⟩

lemma isCompact_cantorApprox (n : ℕ) : IsCompact (cantorApprox n) := by
  induction n with
  | zero => exact isCompact_Icc
  | succ n ih => exact (ih.image cantorT0_continuous).union (ih.image cantorT1_continuous)

/-- The middle-third Cantor set $K_{\mathbb{R}} \subseteq [1/4, 3/4]$. -/
@[expose] def cantorRealSet : Set ℝ := ⋂ n : ℕ, cantorApprox n

lemma cantorRealSet_def : cantorRealSet = ⋂ n : ℕ, cantorApprox n := rfl

/-- The middle-third Cantor set $K \subset S^1$ embedded in `UnitAddCircle`. -/
def cantorCircleSet : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' cantorRealSet

lemma cantorRealSet_subset_Icc : cantorRealSet ⊆ Set.Icc (1 / 4) (3 / 4) :=
  Set.iInter_subset cantorApprox 0

lemma isCompact_cantorRealSet : IsCompact cantorRealSet :=
  IsCompact.of_isClosed_subset isCompact_Icc
    (isClosed_iInter fun n ↦ (isCompact_cantorApprox n).isClosed)
    cantorRealSet_subset_Icc

lemma isCompact_cantorCircleSet : IsCompact cantorCircleSet :=
  isCompact_cantorRealSet.image continuous_quotient_mk'

lemma isClosed_cantorCircleSet : IsClosed cantorCircleSet :=
  isCompact_cantorCircleSet.isClosed

lemma cantorRealSet_decomp :
    cantorRealSet = cantorT0 '' cantorRealSet ∪ cantorT1 '' cantorRealSet := by
  apply Set.Subset.antisymm
  · intro y hy
    have hsucc : ∀ n : ℕ, y ∈ cantorT0 '' cantorApprox n ∪ cantorT1 '' cantorApprox n :=
      fun n ↦ Set.mem_iInter.mp hy (n + 1)
    by_cases h0 : ∀ n : ℕ, y ∈ cantorT0 '' cantorApprox n
    · obtain ⟨t, ht, rfl⟩ := h0 0
      refine Or.inl ⟨t, Set.mem_iInter.mpr fun n ↦ ?_, rfl⟩
      obtain ⟨s, hs, hst⟩ := h0 n
      exact cantorT0_injective hst ▸ hs
    · push Not at h0
      obtain ⟨N, hN⟩ := h0
      have h1 : ∀ n : ℕ, y ∈ cantorT1 '' cantorApprox n := by
        intro n
        rcases le_or_gt N n with hle | hlt
        · rcases hsucc n with hL | hR
          · exact False.elim (hN (Set.image_mono (cantorApprox_anti hle) hL))
          · exact hR
        · exact Set.image_mono (cantorApprox_anti hlt.le) ((hsucc N).resolve_left hN)
      obtain ⟨t, ht, rfl⟩ := h1 0
      refine Or.inr ⟨t, Set.mem_iInter.mpr fun n ↦ ?_, rfl⟩
      obtain ⟨s, hs, hst⟩ := h1 n
      exact cantorT1_injective hst ▸ hs
  · rintro y (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · refine Set.mem_iInter.mpr fun n ↦ ?_
      cases n with
      | zero => exact cantorT0_mapsTo_Icc (Set.mem_iInter.mp ht 0)
      | succ n => exact Or.inl ⟨t, Set.mem_iInter.mp ht n, rfl⟩
    · refine Set.mem_iInter.mpr fun n ↦ ?_
      cases n with
      | zero => exact cantorT1_mapsTo_Icc (Set.mem_iInter.mp ht 0)
      | succ n => exact Or.inr ⟨t, Set.mem_iInter.mp ht n, rfl⟩

lemma one_fourth_mem_cantorRealSet : (1 / 4 : ℝ) ∈ cantorRealSet := by
  refine Set.mem_iInter.mpr fun n ↦ ?_
  induction n with
  | zero => simp [cantorApprox]; norm_num
  | succ n ih =>
      refine Or.inl ⟨1 / 4, ih, ?_⟩
      simp only [cantorT0]; norm_num

lemma three_fourths_mem_cantorRealSet : (3 / 4 : ℝ) ∈ cantorRealSet := by
  refine Set.mem_iInter.mpr fun n ↦ ?_
  induction n with
  | zero => simp [cantorApprox]; norm_num
  | succ n ih =>
      refine Or.inr ⟨3 / 4, ih, ?_⟩
      simp only [cantorT1]; norm_num

lemma one_fourth_mem_cantorCircleSet : ((1 / 4 : ℝ) : UnitAddCircle) ∈ cantorCircleSet :=
  ⟨1 / 4, one_fourth_mem_cantorRealSet, rfl⟩

lemma mem_cantorCircleSet_iff_exists_real (z : UnitAddCircle) :
    z ∈ cantorCircleSet ↔ ∃ t ∈ cantorRealSet, (t : UnitAddCircle) = z := Iff.rfl

lemma seven_eighths_not_mem_cantorCircleSet :
    ((7 / 8 : ℝ) : UnitAddCircle) ∉ cantorCircleSet := by
  rintro ⟨t, ht, heq⟩
  obtain ⟨h1, h2⟩ := cantorRealSet_subset_Icc ht
  rw [UnitAddCircle.coe_eq_coe_iff_exists_int_sub] at heq
  obtain ⟨m, hm⟩ := heq
  have hm_lt : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have hm_gt : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  have hm0 : m = 0 := by omega
  subst hm0
  simp at hm
  linarith

lemma mem_cantorCircleSet_iff_mem_cantorRealSet {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t : UnitAddCircle) ∈ cantorCircleSet ↔ t ∈ cantorRealSet := by
  refine ⟨fun ⟨s, hs, heq⟩ ↦ ?_, fun ht ↦ ⟨t, ht, rfl⟩⟩
  obtain ⟨hs1, hs2⟩ := cantorRealSet_subset_Icc hs
  rw [UnitAddCircle.coe_eq_coe_iff_exists_int_sub] at heq
  obtain ⟨m, hm⟩ := heq
  have hm_lt : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
  have hm_gt : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
  have hm0 : m = 0 := by omega
  subst hm0
  have hst : s = t := by simp at hm; linarith
  rwa [← hst]

end CantorSet

section PiecewiseLinearGenerators

private def nodesXA : Fin 6 → ℝ := ![0, 1 / 4, 7 / 12, 23 / 36, 25 / 36, 3 / 4]
private def nodesYA : Fin 6 → ℝ := ![0, 1 / 4, 13 / 36, 5 / 12, 7 / 12, 3 / 4]

private lemma strictMono_nodesXA : StrictMono nodesXA := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesXA] <;> norm_num

private lemma span_nodesXA : nodesXA 5 < nodesXA 0 + 1 := by
  simp [nodesXA]; norm_num

private lemma strictMono_nodesYA : StrictMono nodesYA := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesYA] <;> norm_num

private lemma span_nodesYA : nodesYA 5 < nodesYA 0 + 1 := by
  simp [nodesYA]; norm_num

/-- Generator $a \in \mathrm{Homeo}^+(S^1)$ acting as the Thompson dyadic odometer on $K$ and
fixing $[3/4, 1] \cup [0, 1/4]$ pointwise. -/
def plA : UnitAddCircle ≃ₜ UnitAddCircle :=
  piecewiseLinearCircleHomeomorph nodesXA nodesYA
    strictMono_nodesXA span_nodesXA strictMono_nodesYA span_nodesYA

private def nodesXB : Fin 5 → ℝ := ![0, 1 / 4, 5 / 12, 7 / 12, 3 / 4]
private def nodesYB : Fin 5 → ℝ := ![1 / 2, 7 / 12, 3 / 4, 5 / 4, 17 / 12]

private lemma strictMono_nodesXB : StrictMono nodesXB := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesXB] <;> norm_num

private lemma span_nodesXB : nodesXB 4 < nodesXB 0 + 1 := by
  simp [nodesXB]; norm_num

private lemma strictMono_nodesYB : StrictMono nodesYB := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesYB] <;> norm_num

private lemma span_nodesYB : nodesYB 4 < nodesYB 0 + 1 := by
  simp [nodesYB]; norm_num

/-- Generator $b \in \mathrm{Homeo}^+(S^1)$ swapping the two Cantor halves $K \cap I_0$ and
$K \cap I_1$ and mapping the middle gap $(5/12, 7/12)$ onto $(3/4, 1) \cup [0, 1/4)$. -/
def plB : UnitAddCircle ≃ₜ UnitAddCircle :=
  piecewiseLinearCircleHomeomorph nodesXB nodesYB
    strictMono_nodesXB span_nodesXB strictMono_nodesYB span_nodesYB

private def nodesXH : Fin 4 → ℝ := ![0, 1 / 4, 5 / 12, 7 / 8]
private def nodesYH : Fin 4 → ℝ := ![-1 / 16, 1 / 4, 3 / 4, 7 / 8]

private lemma strictMono_nodesXH : StrictMono nodesXH := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesXH] <;> norm_num

private lemma span_nodesXH : nodesXH 3 < nodesXH 0 + 1 := by
  simp [nodesXH]; norm_num

private lemma strictMono_nodesYH : StrictMono nodesYH := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [nodesYH] <;> norm_num

private lemma span_nodesYH : nodesYH 3 < nodesYH 0 + 1 := by
  simp [nodesYH]; norm_num

/-- North–South homeomorphism $h \in \mathrm{Homeo}^+(S^1)$ with repelling fixed point
$1/4 \in K$, attracting fixed point $7/8 \in S^1 \setminus K$,
and $h^{-1}(K) = T_0(K) \subsetneq K$. -/
def plH : UnitAddCircle ≃ₜ UnitAddCircle :=
  piecewiseLinearCircleHomeomorph nodesXH nodesYH
    strictMono_nodesXH span_nodesXH strictMono_nodesYH span_nodesYH

/-- Symmetric 4-generator IFS $\mathcal{F}_0 = \{a, a^{-1}, b, b^{-1}\}$ preserving $K$. -/
def cantorSymmIFS : Fin 4 → UnitAddCircle ≃ₜ UnitAddCircle
  | ⟨0, _⟩ => plA
  | ⟨1, _⟩ => plA.symm
  | ⟨2, _⟩ => plB
  | ⟨3, _⟩ => plB.symm

/-- The 5-generator circle IFS $\mathcal{F} = \{a, a^{-1}, b, b^{-1}, h\}$ for Theorem A. -/
def theoremA_IFS : Fin 5 → UnitAddCircle ≃ₜ UnitAddCircle
  | ⟨0, _⟩ => plA
  | ⟨1, _⟩ => plA.symm
  | ⟨2, _⟩ => plB
  | ⟨3, _⟩ => plB.symm
  | ⟨4, _⟩ => plH

lemma cantorSymmIFS_isSymmetric : IsSymmetricIFS cantorSymmIFS := by
  intro i
  fin_cases i
  · exact ⟨1, rfl⟩
  · exact ⟨0, by simp [cantorSymmIFS]⟩
  · exact ⟨3, rfl⟩
  · exact ⟨2, by simp [cantorSymmIFS]⟩

end PiecewiseLinearGenerators

section InvarianceAndDynamics

private lemma plCircle_eval_seg {n : ℕ} [NeZero n] {x y : Fin n → ℝ}
    (hx : StrictMono x)
    (hxspan : x ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ <
      x ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ + 1)
    (hy : StrictMono y)
    (hyspan : y ⟨n - 1, Nat.sub_one_lt (NeZero.ne n)⟩ <
      y ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ + 1)
    (k : Fin n) {t : ℝ}
    (ht_icc : t ∈ Set.Icc (x 0) (x 0 + 1))
    (hmem : t ∈ Set.Icc (extCircleNodes x (Fin.castSucc k)) (extCircleNodes x k.succ)) :
    piecewiseLinearCircleHomeomorph x y hx hxspan hy hyspan (t : UnitAddCircle) =
      ((extCircleNodes y (Fin.castSucc k) +
        (extCircleNodes y k.succ - extCircleNodes y (Fin.castSucc k)) *
          ((t - extCircleNodes x (Fin.castSucc k)) /
            (extCircleNodes x k.succ - extCircleNodes x (Fin.castSucc k))) : ℝ) :
        UnitAddCircle) := by
  rw [piecewiseLinearCircleHomeomorph_coe,
    plCircleLift_eq_plCircleBase_of_mem_Icc (y := y) hx hxspan ht_icc,
    plCircleBase_eq_affine_of_mem_Icc (y := y) hx hxspan k hmem]

lemma plA_zero : plA (0 : UnitAddCircle) = (0 : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXA (Fin.castSucc 0) = 0 := by
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h2 : extCircleNodes nodesXA (Fin.succ 0) = 1 / 4 := by
    change extCircleNodes nodesXA (Fin.castSucc 1) = 1 / 4
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h3 : extCircleNodes nodesYA (Fin.castSucc 0) = 0 := by
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  have h4 : extCircleNodes nodesYA (Fin.succ 0) = 1 / 4 := by
    change extCircleNodes nodesYA (Fin.castSucc 1) = 1 / 4
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  have h0 : ((0 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := @AddCircle.coe_zero ℝ _ (1 : ℝ)
  rw [← h0, plA, plCircle_eval_seg strictMono_nodesXA span_nodesXA strictMono_nodesYA span_nodesYA 0
    (by simp [nodesXA])
    (by rw [h1, h2]; norm_num), h1, h2, h3, h4]
  congr 1; ring

lemma plA_coe_of_mem_Icc_1 {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 7 / 12) :
    plA (t : UnitAddCircle) = (cantorT0 t : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXA (Fin.castSucc 1) = 1 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h2 : extCircleNodes nodesXA (Fin.succ 1) = 7 / 12 := by
    change extCircleNodes nodesXA (Fin.castSucc 2) = 7 / 12
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h3 : extCircleNodes nodesYA (Fin.castSucc 1) = 1 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  have h4 : extCircleNodes nodesYA (Fin.succ 1) = 13 / 36 := by
    change extCircleNodes nodesYA (Fin.castSucc 2) = 13 / 36
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  rw [plA, plCircle_eval_seg strictMono_nodesXA span_nodesXA strictMono_nodesYA span_nodesYA 1
    (by simp [nodesXA]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; simp only [cantorT0]; ring

lemma plA_coe_of_mem_Icc_2 {t : ℝ} (ht1 : 7 / 12 ≤ t) (ht2 : t ≤ 23 / 36) :
    plA (t : UnitAddCircle) = ((t - 2 / 9 : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXA (Fin.castSucc 2) = 7 / 12 := by
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h2 : extCircleNodes nodesXA (Fin.succ 2) = 23 / 36 := by
    change extCircleNodes nodesXA (Fin.castSucc 3) = 23 / 36
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h3 : extCircleNodes nodesYA (Fin.castSucc 2) = 13 / 36 := by
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  have h4 : extCircleNodes nodesYA (Fin.succ 2) = 5 / 12 := by
    change extCircleNodes nodesYA (Fin.castSucc 3) = 5 / 12
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  rw [plA, plCircle_eval_seg strictMono_nodesXA span_nodesXA strictMono_nodesYA span_nodesYA 2
    (by simp [nodesXA]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plA_coe_of_mem_Icc_3 {t : ℝ} (ht1 : 23 / 36 ≤ t) (ht2 : t ≤ 25 / 36) :
    plA (t : UnitAddCircle) = ((3 * t - 3 / 2 : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXA (Fin.castSucc 3) = 23 / 36 := by
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h2 : extCircleNodes nodesXA (Fin.succ 3) = 25 / 36 := by
    change extCircleNodes nodesXA (Fin.castSucc 4) = 25 / 36
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h3 : extCircleNodes nodesYA (Fin.castSucc 3) = 5 / 12 := by
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  have h4 : extCircleNodes nodesYA (Fin.succ 3) = 7 / 12 := by
    change extCircleNodes nodesYA (Fin.castSucc 4) = 7 / 12
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  rw [plA, plCircle_eval_seg strictMono_nodesXA span_nodesXA strictMono_nodesYA span_nodesYA 3
    (by simp [nodesXA]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plA_coe_of_mem_Icc_4 {t : ℝ} (ht1 : 25 / 36 ≤ t) (ht2 : t ≤ 3 / 4) :
    plA (t : UnitAddCircle) = ((3 * t - 3 / 2 : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXA (Fin.castSucc 4) = 25 / 36 := by
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h2 : extCircleNodes nodesXA (Fin.succ 4) = 3 / 4 := by
    change extCircleNodes nodesXA (Fin.castSucc 5) = 3 / 4
    rw [extCircleNodes_castSucc]; simp [nodesXA]
  have h3 : extCircleNodes nodesYA (Fin.castSucc 4) = 7 / 12 := by
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  have h4 : extCircleNodes nodesYA (Fin.succ 4) = 3 / 4 := by
    change extCircleNodes nodesYA (Fin.castSucc 5) = 3 / 4
    rw [extCircleNodes_castSucc]; simp [nodesYA]
  rw [plA, plCircle_eval_seg strictMono_nodesXA span_nodesXA strictMono_nodesYA span_nodesYA 4
    (by simp [nodesXA]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plA_image_cantorCircleSet : plA '' cantorCircleSet = cantorCircleSet := by
  ext z
  simp only [Set.mem_image, cantorCircleSet]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [cantorRealSet_decomp] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨hs1, hs2⟩ := cantorRealSet_subset_Icc hs
      have hT0 : cantorT0 s ∈ Set.Icc (1 / 4) (7 / 12) := by
        simp only [cantorT0, Set.mem_Icc]; constructor <;> linarith
      rw [plA_coe_of_mem_Icc_1 hT0.1 hT0.2]
      refine ⟨cantorT0 (cantorT0 s), ?_, rfl⟩
      rw [cantorRealSet_decomp]
      exact Or.inl ⟨cantorT0 s, by rw [cantorRealSet_decomp]; exact Or.inl ⟨s, hs, rfl⟩, rfl⟩
    · rw [cantorRealSet_decomp] at hs
      rcases hs with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · obtain ⟨hu1, hu2⟩ := cantorRealSet_subset_Icc hu
        have hT10 : cantorT1 (cantorT0 u) ∈ Set.Icc (7 / 12) (23 / 36) := by
          simp only [cantorT1, cantorT0, Set.mem_Icc]; constructor <;> linarith
        rw [plA_coe_of_mem_Icc_2 hT10.1 hT10.2]
        have heq : cantorT1 (cantorT0 u) - 2 / 9 = cantorT0 (cantorT1 u) := by
          simp only [cantorT1, cantorT0]; ring
        rw [heq]
        refine ⟨cantorT0 (cantorT1 u), ?_, rfl⟩
        rw [cantorRealSet_decomp]
        exact Or.inl ⟨cantorT1 u, by rw [cantorRealSet_decomp]; exact Or.inr ⟨u, hu, rfl⟩, rfl⟩
      · obtain ⟨hu1, hu2⟩ := cantorRealSet_subset_Icc hu
        have hT11 : cantorT1 (cantorT1 u) ∈ Set.Icc (25 / 36) (3 / 4) := by
          simp only [cantorT1, Set.mem_Icc]; constructor <;> linarith
        rw [plA_coe_of_mem_Icc_4 hT11.1 hT11.2]
        have heq : 3 * cantorT1 (cantorT1 u) - 3 / 2 = cantorT1 u := by
          simp only [cantorT1]; ring
        rw [heq]
        refine ⟨cantorT1 u, ?_, rfl⟩
        rw [cantorRealSet_decomp]
        exact Or.inr ⟨u, hu, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rw [cantorRealSet_decomp] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · rw [cantorRealSet_decomp] at hs
      rcases hs with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · obtain ⟨hu1, hu2⟩ := cantorRealSet_subset_Icc hu
        have hT0 : cantorT0 u ∈ Set.Icc (1 / 4) (7 / 12) := by
          simp only [cantorT0, Set.mem_Icc]; constructor <;> linarith
        refine ⟨(cantorT0 u : UnitAddCircle), ⟨cantorT0 u, ?_, rfl⟩, ?_⟩
        · rw [cantorRealSet_decomp]; exact Or.inl ⟨u, hu, rfl⟩
        · exact plA_coe_of_mem_Icc_1 hT0.1 hT0.2
      · obtain ⟨hu1, hu2⟩ := cantorRealSet_subset_Icc hu
        have hT10 : cantorT1 (cantorT0 u) ∈ Set.Icc (7 / 12) (23 / 36) := by
          simp only [cantorT1, cantorT0, Set.mem_Icc]; constructor <;> linarith
        refine ⟨(cantorT1 (cantorT0 u) : UnitAddCircle), ⟨cantorT1 (cantorT0 u), ?_, rfl⟩, ?_⟩
        · rw [cantorRealSet_decomp]
          exact Or.inr ⟨cantorT0 u, by rw [cantorRealSet_decomp]; exact Or.inl ⟨u, hu, rfl⟩, rfl⟩
        · rw [plA_coe_of_mem_Icc_2 hT10.1 hT10.2]
          congr 1; simp only [cantorT1, cantorT0]; ring
    · obtain ⟨hs1, hs2⟩ := cantorRealSet_subset_Icc hs
      have hT11 : cantorT1 (cantorT1 s) ∈ Set.Icc (25 / 36) (3 / 4) := by
        simp only [cantorT1, Set.mem_Icc]; constructor <;> linarith
      refine ⟨(cantorT1 (cantorT1 s) : UnitAddCircle), ⟨cantorT1 (cantorT1 s), ?_, rfl⟩, ?_⟩
      · rw [cantorRealSet_decomp]
        exact Or.inr ⟨cantorT1 s, by rw [cantorRealSet_decomp]; exact Or.inr ⟨s, hs, rfl⟩, rfl⟩
      · rw [plA_coe_of_mem_Icc_4 hT11.1 hT11.2]
        congr 1; simp only [cantorT1]; ring

lemma plB_coe_of_mem_Icc_0 {t : ℝ} (ht1 : 0 ≤ t) (ht2 : t ≤ 1 / 4) :
    plB (t : UnitAddCircle) = ((1 / 2 + 1 / 3 * t : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXB (Fin.castSucc 0) = 0 := by
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h2 : extCircleNodes nodesXB (Fin.succ 0) = 1 / 4 := by
    change extCircleNodes nodesXB (Fin.castSucc 1) = 1 / 4
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h3 : extCircleNodes nodesYB (Fin.castSucc 0) = 1 / 2 := by
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  have h4 : extCircleNodes nodesYB (Fin.succ 0) = 7 / 12 := by
    change extCircleNodes nodesYB (Fin.castSucc 1) = 7 / 12
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  rw [plB, plCircle_eval_seg strictMono_nodesXB span_nodesXB strictMono_nodesYB span_nodesYB 0
    (by simp [nodesXB]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plB_coe_of_mem_Icc_1 {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 5 / 12) :
    plB (t : UnitAddCircle) = ((t + 1 / 3 : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXB (Fin.castSucc 1) = 1 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h2 : extCircleNodes nodesXB (Fin.succ 1) = 5 / 12 := by
    change extCircleNodes nodesXB (Fin.castSucc 2) = 5 / 12
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h3 : extCircleNodes nodesYB (Fin.castSucc 1) = 7 / 12 := by
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  have h4 : extCircleNodes nodesYB (Fin.succ 1) = 3 / 4 := by
    change extCircleNodes nodesYB (Fin.castSucc 2) = 3 / 4
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  rw [plB, plCircle_eval_seg strictMono_nodesXB span_nodesXB strictMono_nodesYB span_nodesYB 1
    (by simp [nodesXB]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plB_coe_of_mem_Icc_2 {t : ℝ} (ht1 : 5 / 12 ≤ t) (ht2 : t ≤ 7 / 12) :
    plB (t : UnitAddCircle) = ((3 * t - 1 / 2 : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXB (Fin.castSucc 2) = 5 / 12 := by
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h2 : extCircleNodes nodesXB (Fin.succ 2) = 7 / 12 := by
    change extCircleNodes nodesXB (Fin.castSucc 3) = 7 / 12
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h3 : extCircleNodes nodesYB (Fin.castSucc 2) = 3 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  have h4 : extCircleNodes nodesYB (Fin.succ 2) = 5 / 4 := by
    change extCircleNodes nodesYB (Fin.castSucc 3) = 5 / 4
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  rw [plB, plCircle_eval_seg strictMono_nodesXB span_nodesXB strictMono_nodesYB span_nodesYB 2
    (by simp [nodesXB]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plB_coe_of_mem_Icc_3 {t : ℝ} (ht1 : 7 / 12 ≤ t) (ht2 : t ≤ 3 / 4) :
    plB (t : UnitAddCircle) = ((t - 1 / 3 : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXB (Fin.castSucc 3) = 7 / 12 := by
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h2 : extCircleNodes nodesXB (Fin.succ 3) = 3 / 4 := by
    change extCircleNodes nodesXB (Fin.castSucc 4) = 3 / 4
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h3 : extCircleNodes nodesYB (Fin.castSucc 3) = 5 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  have h4 : extCircleNodes nodesYB (Fin.succ 3) = 17 / 12 := by
    change extCircleNodes nodesYB (Fin.castSucc 4) = 17 / 12
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  rw [plB, plCircle_eval_seg strictMono_nodesXB span_nodesXB strictMono_nodesYB span_nodesYB 3
    (by simp [nodesXB]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  have heq : 5 / 4 + (17 / 12 - 5 / 4) * ((t - 7 / 12) / (3 / 4 - 7 / 12)) =
      (t - 1 / 3) + (1 : ℝ) := by ring
  rw [heq, AddCircle.coe_add, AddCircle.coe_period 1, add_zero]

lemma plB_coe_of_mem_Icc_4 {t : ℝ} (ht1 : 3 / 4 ≤ t) (ht2 : t ≤ 1) :
    plB (t : UnitAddCircle) = ((5 / 12 + 1 / 3 * (t - 3 / 4) : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXB (Fin.castSucc 4) = 3 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesXB]
  have h2 : extCircleNodes nodesXB (Fin.succ 4) = 1 := by
    change extCircleNodes nodesXB (Fin.last 5) = 1
    rw [extCircleNodes_last]; simp [nodesXB]
  have h3 : extCircleNodes nodesYB (Fin.castSucc 4) = 17 / 12 := by
    rw [extCircleNodes_castSucc]; simp [nodesYB]
  have h4 : extCircleNodes nodesYB (Fin.succ 4) = 3 / 2 := by
    change extCircleNodes nodesYB (Fin.last 5) = 3 / 2
    rw [extCircleNodes_last]; simp [nodesYB]; norm_num
  rw [plB, plCircle_eval_seg strictMono_nodesXB span_nodesXB strictMono_nodesYB span_nodesYB 4
    (by simp [nodesXB]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  have heq : 17 / 12 + (3 / 2 - 17 / 12) * ((t - 3 / 4) / (1 - 3 / 4)) =
      (5 / 12 + 1 / 3 * (t - 3 / 4)) + (1 : ℝ) := by ring
  rw [heq, AddCircle.coe_add, AddCircle.coe_period 1, add_zero]

lemma plB_image_cantorCircleSet : plB '' cantorCircleSet = cantorCircleSet := by
  ext z
  simp only [Set.mem_image, cantorCircleSet]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rw [cantorRealSet_decomp] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨hs1, hs2⟩ := cantorRealSet_subset_Icc hs
      have hT0 : cantorT0 s ∈ Set.Icc (1 / 4) (5 / 12) := by
        simp only [cantorT0, Set.mem_Icc]; constructor <;> linarith
      rw [plB_coe_of_mem_Icc_1 hT0.1 hT0.2]
      have heq : cantorT0 s + 1 / 3 = cantorT1 s := by simp only [cantorT0, cantorT1]; ring
      rw [heq]
      refine ⟨cantorT1 s, ?_, rfl⟩
      rw [cantorRealSet_decomp]; exact Or.inr ⟨s, hs, rfl⟩
    · obtain ⟨hs1, hs2⟩ := cantorRealSet_subset_Icc hs
      have hT1 : cantorT1 s ∈ Set.Icc (7 / 12) (3 / 4) := by
        simp only [cantorT1, Set.mem_Icc]; constructor <;> linarith
      rw [plB_coe_of_mem_Icc_3 hT1.1 hT1.2]
      have heq : cantorT1 s - 1 / 3 = cantorT0 s := by simp only [cantorT0, cantorT1]; ring
      rw [heq]
      refine ⟨cantorT0 s, ?_, rfl⟩
      rw [cantorRealSet_decomp]; exact Or.inl ⟨s, hs, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    rw [cantorRealSet_decomp] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨hs1, hs2⟩ := cantorRealSet_subset_Icc hs
      have hT1 : cantorT1 s ∈ Set.Icc (7 / 12) (3 / 4) := by
        simp only [cantorT1, Set.mem_Icc]; constructor <;> linarith
      refine ⟨(cantorT1 s : UnitAddCircle), ⟨cantorT1 s, ?_, rfl⟩, ?_⟩
      · rw [cantorRealSet_decomp]; exact Or.inr ⟨s, hs, rfl⟩
      · rw [plB_coe_of_mem_Icc_3 hT1.1 hT1.2]
        congr 1; simp only [cantorT0, cantorT1]; ring
    · obtain ⟨hs1, hs2⟩ := cantorRealSet_subset_Icc hs
      have hT0 : cantorT0 s ∈ Set.Icc (1 / 4) (5 / 12) := by
        simp only [cantorT0, Set.mem_Icc]; constructor <;> linarith
      refine ⟨(cantorT0 s : UnitAddCircle), ⟨cantorT0 s, ?_, rfl⟩, ?_⟩
      · rw [cantorRealSet_decomp]; exact Or.inl ⟨s, hs, rfl⟩
      · rw [plB_coe_of_mem_Icc_1 hT0.1 hT0.2]
        congr 1; simp only [cantorT0, cantorT1]; ring

lemma plA_symm_image_cantorCircleSet : plA.symm '' cantorCircleSet = cantorCircleSet := by
  calc plA.symm '' cantorCircleSet
      = plA.symm '' (plA '' cantorCircleSet) := by rw [plA_image_cantorCircleSet]
    _ = (plA.symm ∘ plA) '' cantorCircleSet := (Set.image_comp _ _ _).symm
    _ = cantorCircleSet := by simp [Set.image_id']

lemma plB_symm_image_cantorCircleSet : plB.symm '' cantorCircleSet = cantorCircleSet := by
  calc plB.symm '' cantorCircleSet
      = plB.symm '' (plB '' cantorCircleSet) := by rw [plB_image_cantorCircleSet]
    _ = (plB.symm ∘ plB) '' cantorCircleSet := (Set.image_comp _ _ _).symm
    _ = cantorCircleSet := by simp [Set.image_id']

lemma plH_coe_of_mem_Icc_0 {t : ℝ} (ht1 : 0 ≤ t) (ht2 : t ≤ 1 / 4) :
    plH (t : UnitAddCircle) = ((5 / 4 * t - 1 / 16 : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXH (Fin.castSucc 0) = 0 := by
    rw [extCircleNodes_castSucc]; simp [nodesXH]
  have h2 : extCircleNodes nodesXH (Fin.succ 0) = 1 / 4 := by
    change extCircleNodes nodesXH (Fin.castSucc 1) = 1 / 4
    rw [extCircleNodes_castSucc]; simp [nodesXH]
  have h3 : extCircleNodes nodesYH (Fin.castSucc 0) = -1 / 16 := by
    rw [extCircleNodes_castSucc]; simp [nodesYH]
  have h4 : extCircleNodes nodesYH (Fin.succ 0) = 1 / 4 := by
    change extCircleNodes nodesYH (Fin.castSucc 1) = 1 / 4
    rw [extCircleNodes_castSucc]; simp [nodesYH]
  rw [plH, plCircle_eval_seg strictMono_nodesXH span_nodesXH strictMono_nodesYH span_nodesYH 0
    (by simp [nodesXH]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plH_coe_of_mem_Icc_1 {t : ℝ} (ht1 : 1 / 4 ≤ t) (ht2 : t ≤ 5 / 12) :
    plH (t : UnitAddCircle) = ((3 * t - 1 / 2 : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXH (Fin.castSucc 1) = 1 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesXH]
  have h2 : extCircleNodes nodesXH (Fin.succ 1) = 5 / 12 := by
    change extCircleNodes nodesXH (Fin.castSucc 2) = 5 / 12
    rw [extCircleNodes_castSucc]; simp [nodesXH]
  have h3 : extCircleNodes nodesYH (Fin.castSucc 1) = 1 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesYH]
  have h4 : extCircleNodes nodesYH (Fin.succ 1) = 3 / 4 := by
    change extCircleNodes nodesYH (Fin.castSucc 2) = 3 / 4
    rw [extCircleNodes_castSucc]; simp [nodesYH]
  rw [plH, plCircle_eval_seg strictMono_nodesXH span_nodesXH strictMono_nodesYH span_nodesYH 1
    (by simp [nodesXH]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plH_coe_of_mem_Icc_2 {t : ℝ} (ht1 : 5 / 12 ≤ t) (ht2 : t ≤ 7 / 8) :
    plH (t : UnitAddCircle) = ((3 / 4 + 3 / 11 * (t - 5 / 12) : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXH (Fin.castSucc 2) = 5 / 12 := by
    rw [extCircleNodes_castSucc]; simp [nodesXH]
  have h2 : extCircleNodes nodesXH (Fin.succ 2) = 7 / 8 := by
    change extCircleNodes nodesXH (Fin.castSucc 3) = 7 / 8
    rw [extCircleNodes_castSucc]; simp [nodesXH]
  have h3 : extCircleNodes nodesYH (Fin.castSucc 2) = 3 / 4 := by
    rw [extCircleNodes_castSucc]; simp [nodesYH]
  have h4 : extCircleNodes nodesYH (Fin.succ 2) = 7 / 8 := by
    change extCircleNodes nodesYH (Fin.castSucc 3) = 7 / 8
    rw [extCircleNodes_castSucc]; simp [nodesYH]
  rw [plH, plCircle_eval_seg strictMono_nodesXH span_nodesXH strictMono_nodesYH span_nodesYH 2
    (by simp [nodesXH]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plH_coe_of_mem_Icc_3 {t : ℝ} (ht1 : 7 / 8 ≤ t) (ht2 : t ≤ 1) :
    plH (t : UnitAddCircle) = ((7 / 8 + 1 / 2 * (t - 7 / 8) : ℝ) : UnitAddCircle) := by
  have h1 : extCircleNodes nodesXH (Fin.castSucc 3) = 7 / 8 := by
    rw [extCircleNodes_castSucc]; simp [nodesXH]
  have h2 : extCircleNodes nodesXH (Fin.succ 3) = 1 := by
    change extCircleNodes nodesXH (Fin.last 4) = 1
    rw [extCircleNodes_last]; simp [nodesXH]
  have h3 : extCircleNodes nodesYH (Fin.castSucc 3) = 7 / 8 := by
    rw [extCircleNodes_castSucc]; simp [nodesYH]
  have h4 : extCircleNodes nodesYH (Fin.succ 3) = 15 / 16 := by
    change extCircleNodes nodesYH (Fin.last 4) = 15 / 16
    rw [extCircleNodes_last]; simp [nodesYH]; norm_num
  rw [plH, plCircle_eval_seg strictMono_nodesXH span_nodesXH strictMono_nodesYH span_nodesYH 3
    (by simp [nodesXH]; constructor <;> linarith)
    (by rw [h1, h2]; exact ⟨ht1, ht2⟩), h1, h2, h3, h4]
  congr 1; ring

lemma plH_symm_image_cantorCircleSet :
    plH.symm '' cantorCircleSet = ((↑) : ℝ → UnitAddCircle) '' (cantorT0 '' cantorRealSet) := by
  ext z
  simp only [Set.mem_image, cantorCircleSet]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨ht1, ht2⟩ := cantorRealSet_subset_Icc ht
    have hT0 : cantorT0 t ∈ Set.Icc (1 / 4) (5 / 12) := by
      simp only [cantorT0, Set.mem_Icc]; constructor <;> linarith
    have hH : plH ((cantorT0 t : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
      rw [plH_coe_of_mem_Icc_1 hT0.1 hT0.2]
      congr 1; simp only [cantorT0]; ring
    exact ⟨cantorT0 t, ⟨t, ht, rfl⟩, (plH.symm_apply_eq.mpr hH.symm).symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨ht1, ht2⟩ := cantorRealSet_subset_Icc ht
    have hT0 : cantorT0 t ∈ Set.Icc (1 / 4) (5 / 12) := by
      simp only [cantorT0, Set.mem_Icc]; constructor <;> linarith
    have hH : plH ((cantorT0 t : ℝ) : UnitAddCircle) = (t : UnitAddCircle) := by
      rw [plH_coe_of_mem_Icc_1 hT0.1 hT0.2]
      congr 1; simp only [cantorT0]; ring
    exact ⟨(t : UnitAddCircle), ⟨t, ht, rfl⟩, plH.symm_apply_eq.mpr hH.symm⟩

lemma plH_symm_image_cantorCircleSet_ssubset :
    plH.symm '' cantorCircleSet ⊂ cantorCircleSet := by
  rw [plH_symm_image_cantorCircleSet]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨cantorT0 t, ?_, rfl⟩
    rw [cantorRealSet_decomp]; exact Or.inl ⟨t, ht, rfl⟩
  · intro hsub
    have h34 : ((3 / 4 : ℝ) : UnitAddCircle) ∈ cantorCircleSet :=
      ⟨3 / 4, three_fourths_mem_cantorRealSet, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, heq⟩ := hsub h34
    obtain ⟨ht1, ht2⟩ := cantorRealSet_subset_Icc ht
    rw [UnitAddCircle.coe_eq_coe_iff_exists_int_sub] at heq
    obtain ⟨m, hm⟩ := heq
    have hm_lt : m < 1 := by
      exact_mod_cast (by simp only [cantorT0] at hm; linarith : (m : ℝ) < 1)
    have hm_gt : -1 < m := by
      exact_mod_cast (by simp only [cantorT0] at hm; linarith : (-1 : ℝ) < m)
    have hm0 : m = 0 := by omega
    subst hm0
    have hlin : cantorT0 t - 3 / 4 = 0 := by simp at hm; linarith
    simp only [cantorT0] at hlin
    linarith

lemma plH_fixed_seven_eighths :
    plH ((7 / 8 : ℝ) : UnitAddCircle) = ((7 / 8 : ℝ) : UnitAddCircle) := by
  rw [plH_coe_of_mem_Icc_2 (by norm_num) (by norm_num)]
  congr 1; norm_num

lemma plB_half_eq_zero :
    plB ((1 / 2 : ℝ) : UnitAddCircle) = (0 : UnitAddCircle) := by
  rw [plB_coe_of_mem_Icc_2 (by norm_num) (by norm_num)]
  have h1 : ((3 * (1 / 2 : ℝ) - 1 / 2 : ℝ) : UnitAddCircle) = ((1 : ℝ) : UnitAddCircle) := by
    congr 1; norm_num
  rw [h1, AddCircle.coe_period 1]

lemma invIFS_theoremA_image_cantorCircleSet_subset (i : Fin 5) :
    (invIFS theoremA_IFS i) '' cantorCircleSet ⊆ cantorCircleSet := by
  fin_cases i
  · simp [theoremA_IFS, plA_symm_image_cantorCircleSet]
  · simp [theoremA_IFS, plA_image_cantorCircleSet]
  · simp [theoremA_IFS, plB_symm_image_cantorCircleSet]
  · simp [theoremA_IFS, plB_image_cantorCircleSet]
  · simp only [invIFS_apply, theoremA_IFS]
    exact plH_symm_image_cantorCircleSet_ssubset.1

lemma invWordMap_theoremA_mem_cantorCircleSet (ω : ℕ → Fin 5) (n : ℕ) {z : UnitAddCircle}
    (hz : z ∈ cantorCircleSet) :
    wordMap (invIFS theoremA_IFS) ω n z ∈ cantorCircleSet := by
  induction n with
  | zero => simpa using hz
  | succ n ih =>
      rw [wordMap_succ]
      exact invIFS_theoremA_image_cantorCircleSet_subset (ω n) ⟨_, ih, rfl⟩

end InvarianceAndDynamics

end

end Papers.arxiv_2601_18530
