module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Ermes Franch, Chunlei Li, Angelica Piccirillo,
"Decoding Desarguesian spread codes beyond half minimum distance",
arXiv:2607.16890 (v1), https://arxiv.org/abs/2607.16890v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2607_16890/README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2607_16890.SubspaceExpansion
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount

/-!
# Subspace Reduction and Zero-Reduction Probability Lower Bounds

Formalization of the reducing function $f_{\mathrm{red}}(V, y) = \bigcap_i y_i V$, its basic lattice
and subfield stability properties, and the zero-reduction probability lower bounds from Definition 6
and Remark 1 of Ermes Franch, Chunlei Li, and Angelica Piccirillo, *"Decoding Desarguesian spread
codes beyond half minimum distance"* (`arXiv:2607.16890v1`).

## Main declarations

* `reduceSubspace`, `reduceSubspace_def`, `mem_reduceSubspace_iff`, `reduceSubspace_le`,
  `reduceSubspace_mono`, `reduceSubspace_le_comp`, `reduceSubspace_snoc`, `reduceSubspace_bot`,
  `reduceSubspace_top`, `reduceSubspace_eq_self_of_forall_mem`,
  `reduceSubspace_scaledSubspace_toSubmodule_eq`.
* `reduceSubspace_eq_bot_of_finrank_lt_two`, `card_reduceSubspace_ne_bot_le`,
  `prob_reduceSubspace_eq_bot_ge`, `prob_reduceSubspace_eq_bot_joint_ge`.

## Source correspondence

* `Decoding.tex`:
  * Definition 6 (lines 109–121): `reduceSubspace` and basic API.
  * Remark 1 (`\label{prop: probability reduction goes to zero}`, lines 123–155):
    `reduceSubspace_eq_bot_of_finrank_lt_two`, `card_reduceSubspace_ne_bot_le`,
    `prob_reduceSubspace_eq_bot_ge`, `prob_reduceSubspace_eq_bot_joint_ge`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_16890

open SubspaceCode

/-! ### 1. Reducing function -/

section ReduceSubspace

variable {F E ι κ : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- For an $F$-subspace $V \le E$ and a family of multipliers $y : \iota \to E$, the reduced
subspace is the intersection $f_{\mathrm{red}}(V, y) = \bigcap_{i \in \iota} y_i V$. -/
def reduceSubspace (V : Submodule F E) (y : ι → E) : Submodule F E :=
  ⨅ i, scaledSubspace F (y i) V

variable (F) in
/-- Definitional expansion of `reduceSubspace`. -/
lemma reduceSubspace_def (V : Submodule F E) (y : ι → E) :
    reduceSubspace F V y = ⨅ i, scaledSubspace F (y i) V := by
  rfl

/-- Membership characterization for `reduceSubspace`: $z \in f_{\mathrm{red}}(V, y)$ if and only
if $z \in y_i V$ for every $i$. -/
@[simp, grind =] lemma mem_reduceSubspace_iff {V : Submodule F E} {y : ι → E} {z : E} :
    z ∈ reduceSubspace F V y ↔ ∀ i, z ∈ scaledSubspace F (y i) V :=
  Submodule.mem_iInf _

/-- Each component $y_i V$ contains the reduced subspace $f_{\mathrm{red}}(V, y)$. -/
lemma reduceSubspace_le (V : Submodule F E) (y : ι → E) (i : ι) :
    reduceSubspace F V y ≤ scaledSubspace F (y i) V :=
  iInf_le (fun j ↦ scaledSubspace F (y j) V) i

/-- Subspace reduction is monotone in the subspace argument $V$. -/
lemma reduceSubspace_mono {V₁ V₂ : Submodule F E} (h : V₁ ≤ V₂) (y : ι → E) :
    reduceSubspace F V₁ y ≤ reduceSubspace F V₂ y :=
  iInf_mono fun i ↦ scaledSubspace_mono (y i) h

/-- Passing to a sub-family $y \circ f$ enlarges the reduced subspace. -/
lemma reduceSubspace_le_comp (V : Submodule F E) (y : ι → E) (f : κ → ι) :
    reduceSubspace F V y ≤ reduceSubspace F V (y ∘ f) :=
  le_iInf fun j ↦ reduceSubspace_le V y (f j)

/-- Appending a multiplier $z$ to $y : \mathrm{Fin}\,\alpha \to E$ intersects the reduction with
$z V$. -/
lemma reduceSubspace_snoc {α : ℕ} (V : Submodule F E) (y : Fin α → E) (z : E) :
    reduceSubspace F V (Fin.snoc y z) = reduceSubspace F V y ⊓ scaledSubspace F z V := by
  simp_rw [reduceSubspace_def]
  refine le_antisymm
    (le_inf (le_iInf fun j ↦ by
      simpa only [Fin.snoc_castSucc] using
        iInf_le (fun i ↦ scaledSubspace F (Fin.snoc y z i) V) j.castSucc)
      (by
        simpa only [Fin.snoc_last] using
          iInf_le (fun i ↦ scaledSubspace F (Fin.snoc y z i) V) (Fin.last α)))
    (le_iInf fun i ↦ i.lastCases (by simp) fun j ↦ by
      simpa using inf_le_of_left_le (iInf_le (fun k ↦ scaledSubspace F (y k) V) j))

/-- Reducing the zero subspace by any nonempty family of multipliers yields $\bot$. -/
@[simp, grind =] lemma reduceSubspace_bot [Nonempty ι] (y : ι → E) :
    reduceSubspace F (⊥ : Submodule F E) y = ⊥ := by
  rw [reduceSubspace_def]
  exact le_antisymm ((iInf_le _ (Classical.arbitrary ι)).trans (by simp)) bot_le

/-- Reducing the ambient space $\top$ by a family of nonzero multipliers yields $\top$. -/
lemma reduceSubspace_top {y : ι → E} (hy : ∀ i, y i ≠ 0) :
    reduceSubspace F (⊤ : Submodule F E) y = ⊤ := by
  rw [eq_top_iff]
  intro z _
  rw [mem_reduceSubspace_iff]
  intro i
  exact (mem_scaledSubspace_iff_inv_mul (hy i)).mpr trivial

/-- Any $K$-linear subspace $W \le E$ is fixed by reduction along any nonempty family of nonzero
elements of $K$. -/
lemma reduceSubspace_eq_self_of_forall_mem [Nonempty ι] {K : IntermediateField F E}
    (W : Submodule K E) {y : ι → E} (hy : ∀ i, y i ∈ K ∧ y i ≠ 0) :
    reduceSubspace F (W.restrictScalars F) y = W.restrictScalars F := by
  ext z
  rw [mem_reduceSubspace_iff]
  constructor
  · intro hz
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hmem : (y i₀)⁻¹ * z ∈ W.restrictScalars F :=
      (mem_scaledSubspace_iff_inv_mul (hy i₀).2).mp (hz i₀)
    have hmul : (⟨y i₀, (hy i₀).1⟩ : K) • ((y i₀)⁻¹ * z) ∈ W := W.smul_mem _ hmem
    change (y i₀) * ((y i₀)⁻¹ * z) ∈ W at hmul
    rwa [mul_inv_cancel_left₀ (hy i₀).2] at hmul
  · intro hz i
    rw [mem_scaledSubspace_iff_inv_mul (hy i).2]
    exact W.smul_mem ⟨(y i)⁻¹, K.inv_mem (hy i).1⟩ hz

/-- Reduction along any nonempty family of nonzero elements of $K$ leaves every codeword $a K$
unchanged. -/
lemma reduceSubspace_scaledSubspace_toSubmodule_eq [Nonempty ι] {K : IntermediateField F E}
    (a : E) {y : ι → E} (hy : ∀ i, y i ∈ K ∧ y i ≠ 0) :
    reduceSubspace F (scaledSubspace F a K.toSubmodule) y =
      scaledSubspace F a K.toSubmodule := by
  rw [scaledSubspace_toSubmodule_eq_span]
  exact reduceSubspace_eq_self_of_forall_mem (Submodule.span K {a}) hy

end ReduceSubspace

/-! ### 2. Zero-reduction probability lower bound -/

section ReductionProbability

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma inv_mul_notMem_range_of_linearIndependent {s : ℕ} (hs : 2 ≤ s) {y : Fin s → E}
    (hy : LinearIndependent F y) :
    (y ⟨1, by omega⟩)⁻¹ * y ⟨0, by omega⟩ ∉ Set.range (algebraMap F E) := by
  have hy1 : y ⟨1, by omega⟩ ≠ 0 := hy.ne_zero ⟨1, by omega⟩
  rintro ⟨c, hc⟩
  have hrel : c • y ⟨1, by omega⟩ = y ⟨0, by omega⟩ := by
    rw [Algebra.smul_def, hc, mul_comm, mul_inv_cancel_left₀ hy1]
  have hsum : ∑ i : Fin s,
      (if i = ⟨1, by omega⟩ then c else if i = ⟨0, by omega⟩ then (-1 : F) else 0) • y i = 0 := by
    have h01 : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [Finset.sum_eq_add ⟨1, by omega⟩ ⟨0, by omega⟩ h01.symm]
    · simp [hrel]
    · intro j _ hj
      simp [hj.1, hj.2]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcoeff := Fintype.linearIndependent_iff.mp hy _ hsum ⟨0, by omega⟩
  have h01 : (⟨0, by omega⟩ : Fin s) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  simp [h01] at hcoeff

private lemma finrank_sup_scaledSubspace_eq_two {u : E} (hu : u ∉ Set.range (algebraMap F E))
    {L : Submodule F E} (hL : Module.finrank F L = 1) :
    Module.finrank F ↥(L ⊔ scaledSubspace F u L) = 2 := by
  have : FiniteDimensional F L := Module.finite_of_finrank_eq_succ hL
  have hu0 : u ≠ 0 := fun h ↦ hu ⟨0, by rw [map_zero, h]⟩
  have hdisj : L ⊓ scaledSubspace F u L = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hLx : F ∙ x = L := by
      have hle : F ∙ x ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx.1)
      have hdim1 : Module.finrank F (F ∙ x) = 1 := finrank_span_singleton hx0
      exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hL])
    have hux : u⁻¹ * x ∈ L := (mem_scaledSubspace_iff_inv_mul hu0).mp hx.2
    rw [← hLx, Submodule.mem_span_singleton] at hux
    rcases hux with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp [hx0, hu0] at hc
    apply hu
    refine ⟨c⁻¹, ?_⟩
    have hmul : (algebraMap F E c * u) * x = x := by
      calc (algebraMap F E c * u) * x = u * (c • x) := by rw [Algebra.smul_def]; ring
        _ = u * (u⁻¹ * x) := by rw [hc]
        _ = x := mul_inv_cancel_left₀ hu0 x
    have h1 : algebraMap F E c * u = 1 := mul_right_cancel₀ hx0 (by simpa using hmul)
    calc algebraMap F E c⁻¹ = (algebraMap F E c)⁻¹ := map_inv₀ _ c
      _ = (algebraMap F E c)⁻¹ * (algebraMap F E c * u) := by rw [h1, mul_one]
      _ = u := inv_mul_cancel_left₀ ((map_ne_zero _).mpr hc0) u
  have : FiniteDimensional F ↥(scaledSubspace F u L) := by
    rw [scaledSubspace_def]; infer_instance
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq L (scaledSubspace F u L)
  rw [hdisj, finrank_bot, add_zero, finrank_scaledSubspace hu0, hL] at h1
  omega

private lemma exists_line_sup_le_of_reduceSubspace_ne_bot {s : ℕ} (hs : 2 ≤ s) {y : Fin s → E}
    (hy : LinearIndependent F y) {V : Submodule F E} (hV : reduceSubspace F V y ≠ ⊥) :
    ∃ L : Submodule F E, Module.finrank F L = 1 ∧
      L ⊔ scaledSubspace F ((y ⟨1, by omega⟩)⁻¹ * y ⟨0, by omega⟩) L ≤ V := by
  have hy0 : y ⟨0, by omega⟩ ≠ 0 := hy.ne_zero ⟨0, by omega⟩
  have hy1 : y ⟨1, by omega⟩ ≠ 0 := hy.ne_zero ⟨1, by omega⟩
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  have hz0' : (y ⟨0, by omega⟩)⁻¹ * z ∈ V :=
    (mem_scaledSubspace_iff_inv_mul hy0).mp ((mem_reduceSubspace_iff.mp hz) ⟨0, by omega⟩)
  have hz1' : (y ⟨1, by omega⟩)⁻¹ * z ∈ V :=
    (mem_scaledSubspace_iff_inv_mul hy1).mp ((mem_reduceSubspace_iff.mp hz) ⟨1, by omega⟩)
  set v : E := (y ⟨0, by omega⟩)⁻¹ * z
  have hv0 : v ≠ 0 := mul_ne_zero (inv_ne_zero hy0) hz0
  refine ⟨F ∙ v, finrank_span_singleton hv0,
    sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz0')) ?_⟩
  intro _ hz'
  rcases mem_scaledSubspace_iff.mp hz' with ⟨w, hw, rfl⟩
  rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
  have hmul : (y ⟨1, by omega⟩)⁻¹ * y ⟨0, by omega⟩ * (c • v) =
      c • ((y ⟨1, by omega⟩)⁻¹ * z) := by
    rw [Algebra.smul_def, Algebra.smul_def]
    dsimp only [v]
    calc (y ⟨1, by omega⟩)⁻¹ * y ⟨0, by omega⟩ * (algebraMap F E c * ((y ⟨0, by omega⟩)⁻¹ * z))
        = algebraMap F E c *
            ((y ⟨1, by omega⟩)⁻¹ * (y ⟨0, by omega⟩ * ((y ⟨0, by omega⟩)⁻¹ * z))) := by ring
      _ = algebraMap F E c * ((y ⟨1, by omega⟩)⁻¹ * z) := by rw [mul_inv_cancel_left₀ hy0]
  rw [hmul]
  exact V.smul_mem c hz1'

/-- Every $F$-subspace $V \le E$ of dimension strictly less than $2$ is reduced to $\bot$ by any
linearly independent family of length at least $2$. -/
theorem reduceSubspace_eq_bot_of_finrank_lt_two [FiniteDimensional F E] {s : ℕ} (hs : 2 ≤ s)
    {y : Fin s → E} (hy : LinearIndependent F y) {V : Submodule F E}
    (hV : Module.finrank F V < 2) :
    reduceSubspace F V y = ⊥ := by
  by_contra hne
  obtain ⟨L, hL, hle⟩ := exists_line_sup_le_of_reduceSubspace_ne_bot hs hy hne
  have h2 := finrank_sup_scaledSubspace_eq_two
    (inv_mul_notMem_range_of_linearIndependent hs hy) hL
  have hle' := Submodule.finrank_mono hle
  omega

/-- For $2 \le m \le \dim_F E$ and any linearly independent family $y : \mathrm{Fin}\,s \to E$
($s \ge 2$), the number of $m$-dimensional $F$-subspaces $V \le E$ with
$f_{\mathrm{red}}(V, y) \neq \bot$ is at most
$\genfrac{[}{]}{0pt}{}{n}{1}_q \genfrac{[}{]}{0pt}{}{n - 2}{m - 2}_q$. -/
theorem card_reduceSubspace_ne_bot_le [Finite F] [FiniteDimensional F E] {s m : ℕ}
    (hs : 2 ≤ s) (hm : 2 ≤ m) {y : Fin s → E} (hy : LinearIndependent F y) :
    Nat.card {V : Submodule F E // Module.finrank F V = m ∧ reduceSubspace F V y ≠ ⊥} ≤
      qBinom (Nat.card F) (Module.finrank F E) 1 *
        qBinom (Nat.card F) (Module.finrank F E - 2) (m - 2) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  have : Finite (Submodule F E) := Finite.of_injective (fun W : Submodule F E ↦ (W : Set E))
    SetLike.coe_injective
  have : Fintype (Submodule F E) := Fintype.ofFinite (Submodule F E)
  set u : E := (y ⟨1, by omega⟩)⁻¹ * y ⟨0, by omega⟩
  have hu : u ∉ Set.range (algebraMap F E) := inv_mul_notMem_range_of_linearIndependent hs hy
  set lines : Finset (Submodule F E) := Finset.univ.filter fun L ↦ Module.finrank F L = 1
  set bad : Finset (Submodule F E) :=
    Finset.univ.filter fun V ↦ Module.finrank F V = m ∧ reduceSubspace F V y ≠ ⊥
  set fiber : Submodule F E → Finset (Submodule F E) := fun L ↦
    Finset.univ.filter fun V ↦ L ⊔ scaledSubspace F u L ≤ V ∧ Module.finrank F V = m
  have hsub : bad ⊆ lines.biUnion fiber := by
    intro V hV
    rw [Finset.mem_filter] at hV
    obtain ⟨L, hL, hle⟩ := exists_line_sup_le_of_reduceSubspace_ne_bot hs hy hV.2.2
    exact Finset.mem_biUnion.mpr ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hV.2.1⟩⟩
  have hcard_bad : Nat.card {V : Submodule F E // Module.finrank F V = m ∧
      reduceSubspace F V y ≠ ⊥} = bad.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_lines : lines.card = qBinom (Nat.card F) (Module.finrank F E) 1 := by
    have h := Submodule.natCard_finrank_eq (F := F) (V := E) 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    exact h
  have hcard_fiber : ∀ L ∈ lines,
      (fiber L).card = qBinom (Nat.card F) (Module.finrank F E - 2) (m - 2) := by
    intro L hL
    have hL1 : Module.finrank F L = 1 := (Finset.mem_filter.mp hL).2
    have h2 : Module.finrank F ↥(L ⊔ scaledSubspace F u L) = 2 :=
      finrank_sup_scaledSubspace_eq_two hu hL1
    have h := Submodule.natCard_le_and_le_and_finrank_eq
      (u := L ⊔ scaledSubspace F u L) (a := (⊤ : Submodule F E)) le_top (m - 2)
    rw [finrank_top, h2, Nat.add_sub_of_le hm, Nat.card_eq_fintype_card,
      Fintype.card_subtype] at h
    convert h using 2
    ext V
    simp [fiber]
  rw [hcard_bad]
  calc bad.card ≤ (lines.biUnion fiber).card := Finset.card_le_card hsub
    _ ≤ ∑ L ∈ lines, (fiber L).card := Finset.card_biUnion_le
    _ = ∑ _L ∈ lines, qBinom (Nat.card F) (Module.finrank F E - 2) (m - 2) :=
      Finset.sum_congr rfl hcard_fiber
    _ = lines.card * qBinom (Nat.card F) (Module.finrank F E - 2) (m - 2) := by
      rw [Finset.sum_const, smul_eq_mul]
    _ = qBinom (Nat.card F) (Module.finrank F E) 1 *
        qBinom (Nat.card F) (Module.finrank F E - 2) (m - 2) := by rw [hcard_lines]

private lemma qBinom_succ_succ_mul_pow_sub_one (q : ℚ) {n m : ℕ} (hm : m ≤ n) :
    qBinom q (n + 1) (m + 1) * (q ^ (m + 1) - 1) = qBinom q n m * (q ^ (n + 1) - 1) := by
  rw [qBinom_succ_succ, add_mul, mul_assoc, qBinom_mul_pow_sub_one_ring]
  have hexp : q ^ (m + 1) * q ^ (n - m) = q ^ (n + 1) := by
    rw [← pow_add, show m + 1 + (n - m) = n + 1 by omega]
  calc q ^ (m + 1) * (qBinom q n m * (q ^ (n - m) - 1)) + qBinom q n m * (q ^ (m + 1) - 1)
      = qBinom q n m * (q ^ (m + 1) * q ^ (n - m) - 1) := by ring
    _ = qBinom q n m * (q ^ (n + 1) - 1) := by rw [hexp]

private lemma qBinom_ratio_le_zpow {q n m : ℕ} (hq : 2 ≤ q) (hm : 2 ≤ m) (hmn : m ≤ n) :
    ((qBinom q n 1 * qBinom q (n - 2) (m - 2) : ℕ) : ℚ) / ((qBinom q n m : ℕ) : ℚ) ≤
      (q : ℚ) ^ (2 * (m : ℤ) - (n : ℤ)) := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℚ) ≤ (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hq
    linarith
  have hq_sub_pos : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hpow_pos : ∀ k : ℕ, 1 ≤ k → (0 : ℚ) < (q : ℚ) ^ k - 1 := by
    intro k hk
    have h1 : (1 : ℚ) < (q : ℚ) ^ k := one_lt_pow₀ (by linarith) (by omega)
    linarith
  have hqb_pos : (0 : ℚ) < ((qBinom q n m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q hmn)
  have hmap : ∀ a b : ℕ, ((qBinom q a b : ℕ) : ℚ) = qBinom (q : ℚ) a b := fun a b ↦ by
    simpa using (Nat.castRingHom ℚ).map_qBinom q a b
  have hqb_pos' : (0 : ℚ) < qBinom (q : ℚ) n m := hmap n m ▸ hqb_pos
  have hstep1 : qBinom (q : ℚ) n m * ((q : ℚ) ^ m - 1) =
      qBinom (q : ℚ) (n - 1) (m - 1) * ((q : ℚ) ^ n - 1) := by
    have h := qBinom_succ_succ_mul_pow_sub_one (q : ℚ) (n := n - 1) (m := m - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
  have hstep2 : qBinom (q : ℚ) (n - 1) (m - 1) * ((q : ℚ) ^ (m - 1) - 1) =
      qBinom (q : ℚ) (n - 2) (m - 2) * ((q : ℚ) ^ (n - 1) - 1) := by
    have h := qBinom_succ_succ_mul_pow_sub_one (q : ℚ) (n := n - 2) (m := m - 2) (by omega)
    rwa [show n - 2 + 1 = n - 1 by omega, show m - 2 + 1 = m - 1 by omega] at h
  have hone : qBinom (q : ℚ) n 1 * ((q : ℚ) - 1) = (q : ℚ) ^ n - 1 := by
    have hnat := congrArg (Nat.cast (R := ℚ)) (qBinom_one_right_mul_sub_one q n)
    have h1q : (1 : ℕ) ≤ q ^ n := Nat.one_le_pow n q (by omega)
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub h1q, hmap,
      Nat.cast_pow] at hnat
    exact hnat
  have hprod :
      qBinom (q : ℚ) n 1 * qBinom (q : ℚ) (n - 2) (m - 2) *
          (((q : ℚ) - 1) * ((q : ℚ) ^ (n - 1) - 1)) =
        (((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) * qBinom (q : ℚ) n m := by
    calc qBinom (q : ℚ) n 1 * qBinom (q : ℚ) (n - 2) (m - 2) *
            (((q : ℚ) - 1) * ((q : ℚ) ^ (n - 1) - 1))
        = (qBinom (q : ℚ) n 1 * ((q : ℚ) - 1)) *
            (qBinom (q : ℚ) (n - 2) (m - 2) * ((q : ℚ) ^ (n - 1) - 1)) := by ring
      _ = ((q : ℚ) ^ n - 1) *
            (qBinom (q : ℚ) (n - 1) (m - 1) * ((q : ℚ) ^ (m - 1) - 1)) := by rw [hone, ← hstep2]
      _ = (qBinom (q : ℚ) (n - 1) (m - 1) * ((q : ℚ) ^ n - 1)) *
            ((q : ℚ) ^ (m - 1) - 1) := by ring
      _ = (((q : ℚ) ^ m - 1) * ((q : ℚ) ^ (m - 1) - 1)) * qBinom (q : ℚ) n m := by
          rw [← hstep1]; ring
  have hratio :
      ((qBinom q n 1 * qBinom q (n - 2) (m - 2) : ℕ) : ℚ) / ((qBinom q n m : ℕ) : ℚ) =
        (((q : ℚ) ^ m - 1) / ((q : ℚ) - 1)) *
          (((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (n - 1) - 1)) := by
    rw [Nat.cast_mul, hmap, hmap, hmap, div_mul_div_comm,
      div_eq_div_iff hqb_pos'.ne' (mul_ne_zero hq_sub_pos.ne' (hpow_pos (n - 1) (by omega)).ne')]
    exact hprod
  have hbound1 : ((q : ℚ) ^ m - 1) / ((q : ℚ) - 1) ≤ (q : ℚ) ^ m := by
    rw [div_le_iff₀ hq_sub_pos]
    have hpm : (0 : ℚ) ≤ (q : ℚ) ^ m := pow_nonneg (le_of_lt hq0) m
    nlinarith
  have hbound2 : ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (n - 1) - 1) ≤
      ((q : ℚ) ^ (n - m))⁻¹ := by
    rw [div_le_iff₀ (hpow_pos (n - 1) (by omega)), le_inv_mul_iff₀ (pow_pos hq0 (n - m))]
    have hnm : (1 : ℚ) ≤ (q : ℚ) ^ (n - m) := one_le_pow₀ (by linarith)
    have hexp : (q : ℚ) ^ (n - m) * (q : ℚ) ^ (m - 1) = (q : ℚ) ^ (n - 1) := by
      rw [← pow_add, show (n - m) + (m - 1) = n - 1 by omega]
    calc (q : ℚ) ^ (n - m) * ((q : ℚ) ^ (m - 1) - 1)
        = (q : ℚ) ^ (n - 1) - (q : ℚ) ^ (n - m) := by rw [mul_sub, mul_one, hexp]
      _ ≤ (q : ℚ) ^ (n - 1) - 1 := by linarith
  have hnonneg2 : (0 : ℚ) ≤ ((q : ℚ) ^ (m - 1) - 1) / ((q : ℚ) ^ (n - 1) - 1) :=
    div_nonneg (le_of_lt (hpow_pos (m - 1) (by omega)))
      (le_of_lt (hpow_pos (n - 1) (by omega)))
  have hzpow : (q : ℚ) ^ m * ((q : ℚ) ^ (n - m))⁻¹ = (q : ℚ) ^ (2 * (m : ℤ) - (n : ℤ)) := by
    rw [← zpow_natCast (q : ℚ) m, ← zpow_natCast (q : ℚ) (n - m), ← zpow_neg,
      ← zpow_add₀ (ne_of_gt hq0)]
    congr 1
    omega
  rw [hratio, ← hzpow]
  exact mul_le_mul hbound1 hbound2 hnonneg2 (pow_nonneg (le_of_lt hq0) m)

/-- For a fixed linearly independent family $y : \mathrm{Fin}\,s \to E$ ($s \ge 2$) and a uniformly
random $m$-dimensional $F$-subspace $V \le E$ ($m \le n = \dim_F E$), the proportion of subspaces
satisfying $f_{\mathrm{red}}(V, y) = \bot$ is at least $1 - q^{2m - n}$. -/
theorem prob_reduceSubspace_eq_bot_ge [Finite F] [FiniteDimensional F E] {s m : ℕ}
    (hs : 2 ≤ s) (hmn : m ≤ Module.finrank F E) {y : Fin s → E} (hy : LinearIndependent F y) :
    1 - (Nat.card F : ℚ) ^ (2 * (m : ℤ) - (Module.finrank F E : ℤ)) ≤
      (Nat.card {V : Submodule F E // Module.finrank F V = m ∧ reduceSubspace F V y = ⊥} : ℚ) /
        (Nat.card {V : Submodule F E // Module.finrank F V = m} : ℚ) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  have : Finite (Submodule F E) := Finite.of_injective (fun W : Submodule F E ↦ (W : Set E))
    SetLike.coe_injective
  have : Fintype (Submodule F E) := Fintype.ofFinite (Submodule F E)
  set q := Nat.card F
  set n := Module.finrank F E
  have hq2 : 2 ≤ q := by
    rw [show q = Fintype.card F from Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have htot : Nat.card {V : Submodule F E // Module.finrank F V = m} = qBinom q n m :=
    Submodule.natCard_finrank_eq m
  have htot_pos : (0 : ℚ) < ((qBinom q n m : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.qBinom_pos q hmn)
  have hsplit :
      Nat.card {V : Submodule F E // Module.finrank F V = m ∧ reduceSubspace F V y = ⊥} +
        Nat.card {V : Submodule F E // Module.finrank F V = m ∧ reduceSubspace F V y ≠ ⊥} =
      Nat.card {V : Submodule F E // Module.finrank F V = m} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun V : Submodule F E ↦
          Module.finrank F V = m ∧ reduceSubspace F V y = ⊥) =
        (Finset.univ.filter fun V : Submodule F E ↦ Module.finrank F V = m).filter
          fun V ↦ reduceSubspace F V y = ⊥ := by ext V; simp
    have h2 : (Finset.univ.filter fun V : Submodule F E ↦
          Module.finrank F V = m ∧ reduceSubspace F V y ≠ ⊥) =
        (Finset.univ.filter fun V : Submodule F E ↦ Module.finrank F V = m).filter
          fun V ↦ ¬ reduceSubspace F V y = ⊥ := by ext V; simp
    rw [h1, h2]
    exact Finset.card_filter_add_card_filter_not _
  rw [htot] at hsplit ⊢
  have hsplitQ :
      (Nat.card {V : Submodule F E // Module.finrank F V = m ∧ reduceSubspace F V y = ⊥} : ℚ) /
          ((qBinom q n m : ℕ) : ℚ) =
        1 - (Nat.card {V : Submodule F E // Module.finrank F V = m ∧
              reduceSubspace F V y ≠ ⊥} : ℚ) /
          ((qBinom q n m : ℕ) : ℚ) := by
    have hne : ((qBinom q n m : ℕ) : ℚ) ≠ 0 := ne_of_gt htot_pos
    have hsumQ :
        (Nat.card {V : Submodule F E // Module.finrank F V = m ∧ reduceSubspace F V y = ⊥} : ℚ) +
          (Nat.card {V : Submodule F E // Module.finrank F V = m ∧
            reduceSubspace F V y ≠ ⊥} : ℚ) =
        ((qBinom q n m : ℕ) : ℚ) := by
      simpa only [Nat.cast_add] using congrArg (Nat.cast : ℕ → ℚ) hsplit
    rw [eq_sub_iff_add_eq, ← add_div, hsumQ, div_self hne]
  rw [hsplitQ]
  by_cases hm : 2 ≤ m
  · have hbad : (Nat.card {V : Submodule F E // Module.finrank F V = m ∧
        reduceSubspace F V y ≠ ⊥} : ℚ) ≤
        ((qBinom q n 1 * qBinom q (n - 2) (m - 2) : ℕ) : ℚ) := by
      exact_mod_cast card_reduceSubspace_ne_bot_le hs hm hy
    have hdiv : (Nat.card {V : Submodule F E // Module.finrank F V = m ∧
          reduceSubspace F V y ≠ ⊥} : ℚ) / ((qBinom q n m : ℕ) : ℚ) ≤
        ((qBinom q n 1 * qBinom q (n - 2) (m - 2) : ℕ) : ℚ) / ((qBinom q n m : ℕ) : ℚ) :=
      div_le_div_of_nonneg_right hbad (le_of_lt htot_pos)
    linarith [qBinom_ratio_le_zpow hq2 hm hmn]
  · have hzero : Nat.card {V : Submodule F E // Module.finrank F V = m ∧
        reduceSubspace F V y ≠ ⊥} = 0 := by
      rw [Nat.card_eq_zero]
      left
      exact ⟨fun ⟨V, hVm, hne⟩ ↦ hne (reduceSubspace_eq_bot_of_finrank_lt_two hs hy (by omega))⟩
    have hnn : (0 : ℚ) ≤ (q : ℚ) ^ (2 * (m : ℤ) - (n : ℤ)) :=
      zpow_nonneg (Nat.cast_nonneg q) _
    rw [hzero]
    simp [hnn]

/-- Joint probability lower bound over uniformly random pairs $(V, y)$ of an $m$-dimensional
$F$-subspace $V \le E$ and an $F$-linearly independent tuple $y : \mathrm{Fin}\,s \to K$
($2 \le s \le \dim_F K$). -/
theorem prob_reduceSubspace_eq_bot_joint_ge [Finite F] [FiniteDimensional F E]
    (K : IntermediateField F E) {s m : ℕ} (hs : 2 ≤ s) (hsK : s ≤ Module.finrank F K)
    (hmn : m ≤ Module.finrank F E) :
    1 - (Nat.card F : ℚ) ^ (2 * (m : ℤ) - (Module.finrank F E : ℤ)) ≤
      (Nat.card {p : {V : Submodule F E // Module.finrank F V = m} ×
          {y : Fin s → K // LinearIndependent F y} //
          reduceSubspace F p.1.1 (fun i ↦ (p.2.1 i : E)) = ⊥} : ℚ) /
        (Nat.card ({V : Submodule F E // Module.finrank F V = m} ×
          {y : Fin s → K // LinearIndependent F y}) : ℚ) := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have : Finite E := Module.finite_of_finite F
  have : Fintype E := Fintype.ofFinite E
  have : Finite K := Finite.of_injective Subtype.val Subtype.val_injective
  have : Fintype K := Fintype.ofFinite K
  have : Finite (Submodule F E) := Finite.of_injective (fun W : Submodule F E ↦ (W : Set E))
    SetLike.coe_injective
  have : Fintype (Submodule F E) := Fintype.ofFinite (Submodule F E)
  set G := {V : Submodule F E // Module.finrank F V = m}
  set Y := {y : Fin s → K // LinearIndependent F y}
  have hG_pos : 0 < Nat.card G := by
    rw [Submodule.natCard_finrank_eq m]
    exact Nat.qBinom_pos (Nat.card F) hmn
  have hY_nonempty : Nonempty Y := by
    let b := Module.finBasis F K
    refine ⟨⟨fun i ↦ b (Fin.castLE hsK i), ?_⟩⟩
    exact b.linearIndependent.comp (Fin.castLE hsK) (Fin.castLE_injective hsK)
  have hY_pos : 0 < Nat.card Y := Nat.card_pos
  have hden_pos : (0 : ℚ) < (Nat.card (G × Y) : ℚ) := by
    rw [Nat.card_prod]
    exact_mod_cast Nat.mul_pos hG_pos hY_pos
  rw [le_div_iff₀ hden_pos, Nat.card_prod, Nat.cast_mul]
  let e : {p : G × Y // reduceSubspace F p.1.1 (fun i ↦ (p.2.1 i : E)) = ⊥} ≃
      Σ y : Y, {V : Submodule F E //
        Module.finrank F V = m ∧ reduceSubspace F V (fun i ↦ (y.1 i : E)) = ⊥} :=
    { toFun := fun ⟨⟨V, y⟩, h⟩ ↦ ⟨y, ⟨V.1, V.2, h⟩⟩
      invFun := fun ⟨y, ⟨V, hV, h⟩⟩ ↦ ⟨⟨⟨V, hV⟩, y⟩, h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
  have hcard_good :
      Nat.card {p : G × Y // reduceSubspace F p.1.1 (fun i ↦ (p.2.1 i : E)) = ⊥} =
        ∑ y : Y, Nat.card {V : Submodule F E //
          Module.finrank F V = m ∧ reduceSubspace F V (fun i ↦ (y.1 i : E)) = ⊥} := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Nat.card_eq_fintype_card]
  rw [hcard_good, Nat.cast_sum]
  have hterm : ∀ y : Y,
      (1 - (Nat.card F : ℚ) ^ (2 * (m : ℤ) - (Module.finrank F E : ℤ))) * (Nat.card G : ℚ) ≤
        (Nat.card {V : Submodule F E //
          Module.finrank F V = m ∧ reduceSubspace F V (fun i ↦ (y.1 i : E)) = ⊥} : ℚ) := by
    intro y
    have hyE : LinearIndependent F (fun i ↦ (y.1 i : E)) :=
      y.2.map' K.val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have hprob := prob_reduceSubspace_eq_bot_ge (F := F) (E := E) hs hmn hyE
    exact (le_div_iff₀ (by exact_mod_cast hG_pos : (0 : ℚ) < (Nat.card G : ℚ))).mp hprob
  calc (1 - (Nat.card F : ℚ) ^ (2 * (m : ℤ) - (Module.finrank F E : ℤ))) *
        ((Nat.card G : ℚ) * (Nat.card Y : ℚ))
      = ∑ _y : Y, (1 - (Nat.card F : ℚ) ^ (2 * (m : ℤ) - (Module.finrank F E : ℤ))) *
          (Nat.card G : ℚ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]; ring
    _ ≤ ∑ y : Y, (Nat.card {V : Submodule F E //
          Module.finrank F V = m ∧ reduceSubspace F V (fun i ↦ (y.1 i : E)) = ⊥} : ℚ) :=
      Finset.sum_le_sum fun y _ ↦ hterm y

end ReductionProbability

end Papers.arxiv_2607_16890
