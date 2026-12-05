module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17742.IntegralRepCoboundary
public import Papers.arxiv_2609_17742.LaurentMaster
public import Papers.arxiv_2609_17742.QKZFlatness

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import all Papers.arxiv_2609_17742.MultConnection

/-!
# Laurent-Polynomial Flat Sections, Theorem `\ref{thm Lau}`, and Section 6.2 Example

This module completes Section 6.2 of Tarasov--Varchenko (`arXiv:2609.17742v2`):

1. **Laurent coefficient uniqueness and domain slice (`avoidHyperplanes`)**:
   `laurentSum_eq_zero_of_avoidHyperplanes`, `laurentSum_eq_of_avoidHyperplanes`, and
   `exists_avoidHyperplanes_subset_masterDomain`.
2. **Theorem `\ref{thm Lau}` (Sec. 6.2, L2063--2104)**:
   - `laurentPeriodicSum_shift_z`: direct cyclic-shift telescoping of `qkz_integralRep` showing
     `J(t; p z_m) = K_m(z) J(t; z)` on `masterDomain × qkzDomain`.
   - `laurentSectionCoeff_flat`: every Laurent-polynomial coefficient `Q_{k l_1, ..., k l_r}(z)`
     is a flat section of the multiplicative qKZ connection (`\eqref{flat lp}`).
   - `laurentSectionCoeff_monodromy_eigen`: every `Q_{k l_1, ..., k l_r}(z)` is fixed by all
     qKZ monodromy operators `\tilde K_m(z)` (eigenvalue `1`).
   - `thm_laurent_flat_sections`: bundled statement under assumptions `\eqref{sc1}`.
3. **Section 6.2 Example (`r = 1`, `Λ_i = 1`, L2111--2125)**:
   support bounds `[m' + 1, m * n + m']`, nonvanishing top coefficient at `m * n + m'`, exact
   count `(m * n) / k` when `k ∣ m * n`, and combined flatness/monodromy/nonvanishing theorems
   `example_laurent_flat_sections` and `example_top_flat_section_nonzero_of_m'_eq_zero`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2609_17742

public section

open scoped BigOperators
open TauCeti.UqSl2.VermaModule (vec)

/-! ### Part 1: Laurent Coefficient Uniqueness and Domain Slice -/

section LaurentUniqueness

/-- Complement of finitely many coordinate hyperplanes `t_a = 0`, `t_a ∈ F`, and ratio
hyperplanes `t_a = ρ * t_b` (`a ≠ b`, `ρ ∈ R`) in `ℂ^r`. -/
def avoidHyperplanes {r : ℕ} (F R : Finset ℂ) : Set (Fin r → ℂ) :=
  { t | (∀ a : Fin r, t a ≠ 0) ∧ (∀ a : Fin r, t a ∉ F) ∧
    (∀ a b : Fin r, a ≠ b → ∀ ρ ∈ R, t a ≠ ρ * t b) }

theorem avoidHyperplanes_def {r : ℕ} (F R : Finset ℂ) :
    avoidHyperplanes (r := r) F R =
      { t | (∀ a : Fin r, t a ≠ 0) ∧ (∀ a : Fin r, t a ∉ F) ∧
        (∀ a b : Fin r, a ≠ b → ∀ ρ ∈ R, t a ≠ ρ * t b) } := by rfl

@[simp] theorem mem_avoidHyperplanes_iff {r : ℕ} (F R : Finset ℂ) (t : Fin r → ℂ) :
    t ∈ avoidHyperplanes F R ↔
      (∀ a : Fin r, t a ≠ 0) ∧ (∀ a : Fin r, t a ∉ F) ∧
        (∀ a b : Fin r, a ≠ b → ∀ ρ ∈ R, t a ≠ ρ * t b) := Iff.rfl

private theorem poly_sum_smul_eq_zero_of_cofinite {V : Type*} [AddCommGroup V] [Module ℂ V] :
    ∀ (N : ℕ) (Bad : Finset ℂ) (w : ℕ → V),
      (∀ u : ℂ, u ∉ Bad → ∑ m ∈ Finset.range N, u ^ m • w m = 0) → ∀ m < N, w m = 0
  | 0, _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | 1, Bad, w, h, m, hm => by
    obtain rfl : m = 0 := by omega
    obtain ⟨u₀, hu₀⟩ := Infinite.exists_notMem_finset Bad
    simpa using h u₀ hu₀
  | N + 2, Bad, w, h, m, hm => by
    obtain ⟨u₀, hu₀⟩ := Infinite.exists_notMem_finset Bad
    have h0 : ∑ j ∈ Finset.range (N + 2), u₀ ^ j • w j = 0 := h u₀ hu₀
    let w' : ℕ → V := fun j ↦ ∑ l ∈ Finset.Ico (j + 1) (N + 2), u₀ ^ (l - 1 - j) • w l
    have hstep : ∀ u : ℂ, u ∉ insert u₀ Bad →
        ∑ j ∈ Finset.range (N + 1), u ^ j • w' j = 0 := fun u hu ↦ by
      have huB : u ∉ Bad := fun hb ↦ hu (Finset.mem_insert_of_mem hb)
      have hne : u - u₀ ≠ 0 :=
        sub_ne_zero.mpr (fun heq ↦ hu (heq ▸ Finset.mem_insert_self u₀ Bad))
      have hmul : (u - u₀) • ∑ j ∈ Finset.range (N + 1), u ^ j • w' j = 0 := by
        rw [Finset.smul_sum]
        have hre : (∑ j ∈ Finset.range (N + 1), (u - u₀) • (u ^ j • w' j)) =
            ∑ l ∈ Finset.range (N + 2),
              (∑ j ∈ Finset.range l, (u - u₀) * u ^ j * u₀ ^ (l - 1 - j)) • w l := by
          simp_rw [w', Finset.smul_sum, smul_smul, ← mul_assoc]
          have h1 : ∀ j ∈ Finset.range (N + 1),
              (∑ l ∈ Finset.Ico (j + 1) (N + 2),
                ((u - u₀) * u ^ j * u₀ ^ (l - 1 - j)) • w l) =
              ∑ l ∈ Finset.range (N + 2),
                if j < l then ((u - u₀) * u ^ j * u₀ ^ (l - 1 - j)) • w l else 0 :=
            fun j _ ↦ by
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
              ext l; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [Finset.sum_smul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext j; simp only [Finset.mem_filter, Finset.mem_range] at hl ⊢; omega
        rw [hre]
        have hgeom : ∀ l : ℕ,
            (∑ j ∈ Finset.range l, (u - u₀) * u ^ j * u₀ ^ (l - 1 - j)) = u ^ l - u₀ ^ l := by
          intro l; rw [← geom_sum₂_mul u u₀ l, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        simp_rw [hgeom, sub_smul, Finset.sum_sub_distrib, h u huB, h0, sub_self]
      have hinv := congrArg ((u - u₀)⁻¹ • ·) hmul
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
    have htop : w (N + 1) = 0 := by
      simpa [w'] using poly_sum_smul_eq_zero_of_cofinite (N + 1) (insert u₀ Bad) w' hstep N
        (Nat.lt_succ_self N)
    by_cases hmN : m = N + 1
    · exact hmN ▸ htop
    · refine poly_sum_smul_eq_zero_of_cofinite (N + 1) Bad w (fun u hu ↦ ?_) m (by omega)
      have hfull := h u hu; rwa [Finset.sum_range_succ, htop, smul_zero, add_zero] at hfull

private theorem laurent1_sum_smul_eq_zero_of_cofinite {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S : Finset ℤ) (v : ℤ → V) (Bad : Finset ℂ)
    (h : ∀ u : ℂ, u ≠ 0 → u ∉ Bad → ∑ d ∈ S, u ^ d • v d = 0) : ∀ d ∈ S, v d = 0 := by
  classical
  by_cases hS : S = ∅
  · intro d hd; simp [hS] at hd
  have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS
  let dMin : ℤ := S.min' hne; let dMax : ℤ := S.max' hne
  let N : ℕ := (dMax - dMin).toNat + 1
  let w : ℕ → V := fun m ↦ if (dMin + (m : ℤ)) ∈ S then v (dMin + (m : ℤ)) else 0
  have hw0 : ∀ u : ℂ, u ∉ insert (0 : ℂ) Bad → ∑ m ∈ Finset.range N, u ^ m • w m = 0 := by
    intro u hu
    have hu0 : u ≠ 0 := fun h0 ↦ hu (h0 ▸ Finset.mem_insert_self 0 Bad)
    have hscale :=
      congrArg (u ^ (-dMin) • ·) (h u hu0 fun hb ↦ hu (Finset.mem_insert_of_mem hb))
    rw [smul_zero, Finset.smul_sum] at hscale; rw [← hscale]
    have hfilt : ∑ m ∈ Finset.range N, u ^ m • w m =
        ∑ m ∈ (Finset.range N).filter (fun m : ℕ ↦ dMin + (m : ℤ) ∈ S),
          u ^ m • v (dMin + (m : ℤ)) := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [w]; split_ifs <;> simp
    rw [hfilt]
    refine Finset.sum_bij (fun m _ ↦ dMin + (m : ℤ))
      (fun _ hm ↦ (Finset.mem_filter.mp hm).2) (fun _ _ _ _ heq ↦ by omega) (fun d hd ↦ ?_)
      (fun m _ ↦ by
        rw [smul_smul, ← zpow_add₀ hu0, ← zpow_natCast u m]
        congr 2; omega)
    have hle1 : dMin ≤ d := Finset.min'_le S d hd
    have hle2 : d ≤ dMax := Finset.le_max' S d hd
    exact ⟨(d - dMin).toNat, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      have : dMin + ((d - dMin).toNat : ℤ) = d := by omega
      rwa [this]⟩, by omega⟩
  have hwall := poly_sum_smul_eq_zero_of_cofinite N (insert 0 Bad) w hw0
  intro d hd
  have hle1 : dMin ≤ d := Finset.min'_le S d hd; have hle2 : d ≤ dMax := Finset.le_max' S d hd
  have hzero := hwall (d - dMin).toNat (by omega)
  have heq : dMin + ((d - dMin).toNat : ℤ) = d := by omega
  dsimp only [w] at hzero
  simp only [heq, hd, ↓reduceIte] at hzero
  exact hzero

/-- Multivariate Laurent polynomial vanishing theorem for any `ℂ`-module `V` on
`avoidHyperplanes F R`. -/
theorem laurentSum_eq_zero_of_avoidHyperplanes {V : Type*} [AddCommGroup V] [Module ℂ V] :
    ∀ {r : ℕ} (S : Finset (Fin r → ℤ)) (v : (Fin r → ℤ) → V) (F R : Finset ℂ),
      (∀ t ∈ avoidHyperplanes F R, ∑ i ∈ S, (∏ a : Fin r, t a ^ i a) • v i = 0) →
      ∀ i ∈ S, v i = 0
  | 0, S, v, F, R, h, i, hi => by
    have hsum := h Fin.elim0 ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a⟩
    rw [Finset.sum_eq_single i (fun j _ hji ↦ absurd (funext fun a ↦ Fin.elim0 a) hji)
      (fun hnot ↦ absurd hi hnot)] at hsum
    simpa using hsum
  | r + 1, S, v, F, R, h, i, hi => by
    classical
    let d₀ : ℤ := i 0
    let S' : Finset (Fin r → ℤ) := (S.filter (fun j ↦ j 0 = d₀)).image (fun j a ↦ j a.succ)
    let v' : (Fin r → ℤ) → V := fun j' ↦ v (Fin.cons d₀ j')
    have hsub : ∀ t' ∈ avoidHyperplanes F R,
        ∑ j' ∈ S', (∏ a : Fin r, t' a ^ j' a) • v' j' = 0 := fun t' ht' ↦ by
      rcases ht' with ⟨ht'0, ht'F, ht'R⟩
      let Bad : Finset ℂ :=
        F ∪ (Finset.univ.biUnion fun a : Fin r ↦ R.image (· * t' a)) ∪
          (Finset.univ.biUnion fun a : Fin r ↦ R.image (fun ρ ↦ ρ⁻¹ * t' a))
      have h1 : ∀ u : ℂ, u ≠ 0 → u ∉ Bad →
          ∑ d ∈ S.image (fun j ↦ j 0),
            u ^ d • ∑ j ∈ S.filter (fun j ↦ j 0 = d),
              (∏ a : Fin r, t' a ^ j a.succ) • v j = 0 := fun u hu0 huBad ↦ by
        have hcons : Fin.cons (α := fun _ ↦ ℂ) u t' ∈ avoidHyperplanes F R := by
          refine ⟨fun a ↦ Fin.cases hu0 ht'0 a,
            fun a ↦ Fin.cases (fun hF ↦ huBad (Finset.mem_union_left _
              (Finset.mem_union_left _ hF))) ht'F a, fun a b hab ρ hρ heq ↦ ?_⟩
          refine Fin.cases (fun b hab heq ↦ ?_) (fun a' b hab heq ↦ ?_) a b hab heq
          · refine Fin.cases (fun hab _ ↦ hab rfl) (fun b' _ heq ↦ ?_) b hab heq
            simp only [Fin.cons_zero, Fin.cons_succ] at heq
            exact huBad (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨b', Finset.mem_univ _,
                Finset.mem_image.mpr ⟨ρ, hρ, heq.symm⟩⟩)))
          · refine Fin.cases (fun _ heq ↦ ?_) (fun b' hab heq ↦ ?_) b hab heq
            · simp only [Fin.cons_zero, Fin.cons_succ] at heq
              by_cases hρ0 : ρ = 0
              · subst hρ0; rw [zero_mul] at heq; exact ht'0 a' heq
              · exact huBad (Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨a', Finset.mem_univ _, Finset.mem_image.mpr
                    ⟨ρ, hρ, by rw [heq, ← mul_assoc, inv_mul_cancel₀ hρ0, one_mul]⟩⟩))
            · exact ht'R a' b' (fun h' ↦ hab (congrArg Fin.succ h')) ρ hρ (by simpa using heq)
        have htot := h (Fin.cons u t') hcons
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : Fin (r + 1) → ℤ ↦ j 0)
          (t := S.image (fun j ↦ j 0)) (fun j hj ↦ Finset.mem_image_of_mem _ hj)] at htot
        rw [← htot]; refine Finset.sum_congr rfl fun d _ ↦ ?_; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Fin.prod_univ_succ, Fin.cons_zero, (Finset.mem_filter.mp hj).2, smul_smul]
        congr 2
      have hd0 := laurent1_sum_smul_eq_zero_of_cofinite (S.image (fun j ↦ j 0)) _ Bad h1 d₀
        (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
      rw [← hd0]
      refine (Finset.sum_bij (fun j _ ↦ fun a ↦ j a.succ)
        (fun j hj ↦ Finset.mem_image_of_mem _ hj)
        (fun j₁ hj₁ j₂ hj₂ heq ↦ funext fun a ↦ Fin.cases
          ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
          (fun a' ↦ congrFun heq a') a)
        (fun j' hj' ↦ by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hj'; exact ⟨j, hj, rfl⟩)
        (fun j hj ↦ by
          have hcons_eq : Fin.cons (α := fun _ ↦ ℤ) d₀ (fun a ↦ j a.succ) = j :=
            funext fun a ↦ Fin.cases (Finset.mem_filter.mp hj).2.symm (fun _ ↦ rfl) a
          simp [v', hcons_eq])).symm
    have hrec := laurentSum_eq_zero_of_avoidHyperplanes S' v' F R hsub (fun a ↦ i a.succ)
      (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩, rfl⟩)
    simpa [v', show Fin.cons (α := fun _ ↦ ℤ) d₀ (fun a ↦ i a.succ) = i from
      funext fun a ↦ Fin.cases rfl (fun _ ↦ rfl) a] using hrec

/-- Coefficient uniqueness for two finite `ℤ^r`-indexed Laurent sums agreeing on
`avoidHyperplanes F R`. -/
theorem laurentSum_eq_of_avoidHyperplanes {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ}
    (S : Finset (Fin r → ℤ)) (v w : (Fin r → ℤ) → V) (F R : Finset ℂ)
    (h : ∀ t ∈ avoidHyperplanes F R,
      ∑ i ∈ S, (∏ a : Fin r, t a ^ i a) • v i = ∑ i ∈ S, (∏ a : Fin r, t a ^ i a) • w i) :
    ∀ i ∈ S, v i = w i := fun i hi ↦ sub_eq_zero.mp <|
  laurentSum_eq_zero_of_avoidHyperplanes S (fun j ↦ v j - w j) F R
    (fun t ht ↦ by simp_rw [smul_sub, Finset.sum_sub_distrib, h t ht, sub_self]) i hi

/-- For fixed nonzero `z` and primitive `k`-th root of unity `p`, `masterDomain q μ p` contains
an `avoidHyperplanes F R` slice in `t` (with `p`-orbit separation of coordinates). -/
theorem exists_avoidHyperplanes_subset_masterDomain {q p : ℂ} {k n r : ℕ} {μ : Fin n → ℂ}
    {z : Fin n → ℂ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hz : ∀ m, z m ≠ 0) (hμ : ∀ m, μ m ≠ 0) :
    ∃ F R : Finset ℂ, ∀ t ∈ avoidHyperplanes (r := r) F R,
      (t, z) ∈ masterDomain q μ p ∧ Function.Injective t ∧
        (∀ a b : Fin r, a ≠ b → ∀ c : ℤ, p ^ c * t a ≠ t b) := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hzpow_mod : ∀ c : ℤ, ∃ a ∈ Finset.range k, p ^ c = p ^ a := fun c ↦ by
    have hnn : 0 ≤ c % (k : ℤ) := Int.emod_nonneg c (Int.natCast_ne_zero.mpr hk.ne')
    have hlt : (c % (k : ℤ)).toNat < k := by
      have h2 := Int.emod_lt_of_pos c (Int.natCast_pos.mpr hk); omega
    refine ⟨(c % (k : ℤ)).toNat, Finset.mem_range.mpr hlt, ?_⟩
    conv_lhs => rw [← Int.emod_add_mul_ediv c k]
    rw [zpow_add₀ hp0, zpow_mul, zpow_natCast, hp.pow_eq_one, one_zpow, mul_one]
    conv_lhs => rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
  let Pset : Finset ℂ := (Finset.range k).image (fun a ↦ p ^ a)
  let F : Finset ℂ :=
    (Finset.univ.biUnion fun i : Fin n ↦ Pset.image (fun ζ ↦ z i / (μ i * ζ))) ∪
    (Finset.univ.biUnion fun i : Fin n ↦ Pset.image (fun ζ ↦ μ i * z i / ζ))
  let R : Finset ℂ :=
    Pset.image (·⁻¹) ∪ Pset.image (q ^ 2 / ·) ∪ Pset.image (fun ζ ↦ (q ^ 2 * ζ)⁻¹)
  refine ⟨F, R, fun t ⟨ht0, htF, htR⟩ ↦ ?_⟩
  have hPset : ∀ c : ℤ, p ^ c ∈ Pset := fun c ↦ by
    obtain ⟨a, ha, heq⟩ := hzpow_mod c; exact Finset.mem_image.mpr ⟨a, ha, heq.symm⟩
  have hsep : ∀ a b : Fin r, a ≠ b → ∀ c : ℤ, p ^ c * t a ≠ t b := fun a b hab c heq ↦
    htR a b hab (p ^ c)⁻¹ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨p ^ c, hPset c, rfl⟩)))
      (by rw [← heq, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero c hp0), one_mul])
  have hinj : Function.Injective t := fun a b hab ↦
    by_contra fun hne ↦ hsep a b hne 0 (by simpa using hab)
  refine ⟨⟨ht0, hz, fun l i c ↦ ⟨?_, ?_⟩, fun l j hlj c ↦ ⟨?_, ?_, ?_⟩⟩, hinj, hsep⟩
  · intro h0; have h1 := eq_of_sub_eq_zero h0
    have hpc0 := zpow_ne_zero c hp0; have hzi := hz i; have hμi := hμ i
    exact htF l (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨p ^ c, hPset c, by
        field_simp [hzi, hμi, hpc0] at h1 ⊢; linear_combination h1⟩⟩))
  · intro h0; have h1 := eq_of_sub_eq_zero h0
    have hpc0 := zpow_ne_zero c hp0; have hzi := hz i
    exact htF l (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨p ^ c, hPset c, by
        field_simp [hzi, hpc0] at h1 ⊢; linear_combination h1⟩⟩))
  · intro h0; have h1 := eq_of_sub_eq_zero h0; have htj := ht0 j
    exact hsep l j hlj c (by field_simp [htj] at h1; linear_combination -h1)
  · intro h0; have h1 := eq_of_sub_eq_zero h0
    have hpc0 := zpow_ne_zero c hp0; have htj := ht0 j
    exact htR l j hlj (q ^ 2 / p ^ c) (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨p ^ c, hPset c, rfl⟩)))
      (by field_simp [htj, hpc0] at h1 ⊢; linear_combination -h1)
  · intro h0; have h1 := eq_of_sub_eq_zero h0
    by_cases hq0 : q = 0
    · subst hq0; simp at h1
    have hpc0 := zpow_ne_zero c hp0; have htj := ht0 j; have hq20 := pow_ne_zero 2 hq0
    exact htR l j hlj (q ^ 2 * p ^ c)⁻¹ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨p ^ c, hPset c, rfl⟩))
      (by field_simp [htj, hpc0, hq20] at h1 ⊢; linear_combination -h1)

end LaurentUniqueness

/-! ### Part 2: Theorem `\ref{thm Lau}` (Flatness and Monodromy Eigenvectors of `Q_{kl}`) -/

section TheoremLau

/-- Any `c : ℂ` with `c ^ k = 1` for `0 < k` is nonzero. -/
theorem ne_zero_of_pow_eq_one_local {c : ℂ} {k : ℕ} (hk : 0 < k) (hc : c ^ k = 1) :
    c ≠ 0 := by
  intro h0; subst h0; rw [zero_pow hk.ne'] at hc; exact zero_ne_one hc

private noncomputable def finSuccModEquiv {k : ℕ} (hk : 0 < k) : Fin k ≃ Fin k :=
  Equiv.ofBijective (fun c : Fin k ↦ ⟨(c.1 + 1) % k, Nat.mod_lt _ hk⟩)
    (Finite.injective_iff_bijective.mp fun a b hab ↦ by
      have hv : (a.1 + 1) % k = (b.1 + 1) % k := congrArg Fin.val hab
      have ha := a.2; have hb := b.2
      apply Fin.ext
      by_cases ha1 : a.1 + 1 < k <;> by_cases hb1 : b.1 + 1 < k
      · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at hv; omega
      · rw [Nat.mod_eq_of_lt ha1, show b.1 + 1 = k by omega, Nat.mod_self] at hv; omega
      · rw [show a.1 + 1 = k by omega, Nat.mod_self, Nat.mod_eq_of_lt hb1] at hv; omega
      · omega)

private theorem pow_finSuccModEquiv {p : ℂ} {k : ℕ} (hp : p ^ k = 1) (hk : 0 < k) (c : Fin k) :
    p ^ (finSuccModEquiv hk c).1 = p * p ^ c.1 := by
  change p ^ ((c.1 + 1) % k) = p * p ^ c.1
  by_cases hc : c.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hc, pow_succ']
  · have hck : c.1 + 1 = k := by have := c.2; omega
    rw [hck, Nat.mod_self, pow_zero, ← hp, ← pow_succ', hck]

private noncomputable def gridShiftEquiv {r k : ℕ} (hk : 0 < k) (l : Fin r) :
    (Fin r → Fin k) ≃ (Fin r → Fin k) :=
  Equiv.piCongrRight fun a ↦ if a = l then finSuccModEquiv hk else Equiv.refl (Fin k)

private theorem gridPoint_shift {p : ℂ} {k r : ℕ} (hp : p ^ k = 1) (hk : 0 < k) (t : Fin r → ℂ)
    (l : Fin r) (j : Fin r → Fin k) :
    (fun a : Fin r ↦ p ^ (gridShiftEquiv hk l j a).1 * t a) =
      mulShift (fun a : Fin r ↦ p ^ (j a).1 * t a) l p := by
  funext a
  by_cases hal : a = l
  · subst hal
    change p ^ ((if a = a then finSuccModEquiv hk else Equiv.refl (Fin k)) (j a)).1 * t a =
      mulShift (fun a : Fin r ↦ p ^ (j a).1 * t a) a p a
    simp only [↓reduceIte]
    rw [mulShift_same, pow_finSuccModEquiv hp hk, mul_assoc]
  · change p ^ ((if a = l then finSuccModEquiv hk else Equiv.refl (Fin k)) (j a)).1 * t a =
      mulShift (fun a : Fin r ↦ p ^ (j a).1 * t a) l p a
    simp only [hal, ↓reduceIte, Equiv.refl_apply]
    rw [mulShift_ne _ hal]

/-- Flatness of the root-of-unity periodic sum `J(t; p z_m) = K_m(z) J(t; z)` (Sec. 6.2, eq. L2100),
proved directly by summing `qkz_integralRep` over `(Fin k)^r` and telescoping coboundaries via
cyclic shifts. -/
theorem laurentPeriodicSum_shift_z {p q κ : ℂ} {k n r : ℕ}
    {Λ : Fin n → ℤ} {κHat : Fin r → ℕ} {Λ' : Fin n → ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hqk : q ^ k = 1)
    (hκHat : ∀ l : Fin r,
      p ^ κHat l = κ * q ^ (4 * (l.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m))
    (hΛ' : ∀ i : Fin n, p ^ Λ' i = q ^ ((r : ℤ) * Λ i))
    {t : Fin r → ℂ} {z : Fin n → ℂ}
    (htz : (t, z) ∈ masterDomain q (fun i ↦ q ^ Λ i) p)
    (hz : z ∈ qkzDomain q (fun i ↦ q ^ Λ i) p r) (m : Fin n) :
    laurentPeriodicSum p k q Λ κHat Λ' t (mulShift z m p) =
      qkzOp (ne_zero_of_pow_eq_one_local hk hqk)
        (fun i ↦ zpow_ne_zero (Λ i) (ne_zero_of_pow_eq_one_local hk hqk)) κ p r m z
        (laurentPeriodicSum p k q Λ κHat Λ' t z) := by
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one_local hk hqk
  have hμ : ∀ i : Fin n, q ^ Λ i ≠ 0 := fun i ↦ zpow_ne_zero (Λ i) hq0
  let tGrid : (Fin r → Fin k) → Fin r → ℂ := fun j a ↦ p ^ (j a).1 * t a
  have htzGrid : ∀ j : Fin r → Fin k, (tGrid j, z) ∈ masterDomain q (fun i ↦ q ^ Λ i) p := by
    intro j
    refine mulJointOrbit_subset hp0 (isJointMulShiftInvariant_masterDomain hp0) htz ?_
    exact ⟨⟨fun a ↦ ((j a).1 : ℤ), funext fun a ↦ by simp [tGrid]⟩, mem_mulOrbit_self p z⟩
  have hterm : ∀ j : Fin r → Fin k,
      laurentMasterFun p k q Λ κHat Λ' (tGrid j) (mulShift z m p) •
          weightVec q (fun i ↦ q ^ Λ i) (tGrid j) (mulShift z m p) =
        qkzOp hq0 hμ κ p r m z
            (laurentMasterFun p k q Λ κHat Λ' (tGrid j) z •
              weightVec q (fun i ↦ q ^ Λ i) (tGrid j) z) +
          ∑ l : Fin r,
            (laurentMasterFun p k q Λ κHat Λ' (mulShift (tGrid j) l p) z •
                qkzCoboundaryG hq0 hμ κ p r l m (mulShift (tGrid j) l p) z -
              laurentMasterFun p k q Λ κHat Λ' (tGrid j) z •
                qkzCoboundaryG hq0 hμ κ p r l m (tGrid j) z) := by
    intro j
    have hid := congrArg (laurentMasterFun p k q Λ κHat Λ' (tGrid j) z • ·)
      (qkz_integralRep (κ := κ) hq0 hμ hp0 m (htzGrid j) hz)
    rw [smul_smul, mul_comm (laurentMasterFun p k q Λ κHat Λ' (tGrid j) z),
      ← laurentMasterFun_shift_z_mul hp hk hqk hΛ' (htzGrid j) m, smul_add, ← map_smul,
      Finset.smul_sum] at hid
    rw [hid]; congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_sub, smul_smul, mul_comm (laurentMasterFun p k q Λ κHat Λ' (tGrid j) z),
      ← laurentMasterFun_shift_t_mul hp hk hqk hκHat (htzGrid j) l]
  rw [laurentPeriodicSum_def, laurentPeriodicSum_def, map_sum]
  change (∑ j : Fin r → Fin k,
      laurentMasterFun p k q Λ κHat Λ' (tGrid j) (mulShift z m p) •
        weightVec q (fun i ↦ q ^ Λ i) (tGrid j) (mulShift z m p)) = _
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have hcob : ∀ l : Fin r,
      (∑ j : Fin r → Fin k,
        (laurentMasterFun p k q Λ κHat Λ' (mulShift (tGrid j) l p) z •
            qkzCoboundaryG hq0 hμ κ p r l m (mulShift (tGrid j) l p) z -
          laurentMasterFun p k q Λ κHat Λ' (tGrid j) z •
            qkzCoboundaryG hq0 hμ κ p r l m (tGrid j) z)) = 0 := by
    intro l
    let H : (Fin r → Fin k) → WeightSpace q (fun i ↦ q ^ Λ i) r := fun j ↦
      laurentMasterFun p k q Λ κHat Λ' (tGrid j) z •
        qkzCoboundaryG hq0 hμ κ p r l m (tGrid j) z
    have hshift : ∀ j : Fin r → Fin k,
        laurentMasterFun p k q Λ κHat Λ' (mulShift (tGrid j) l p) z •
            qkzCoboundaryG hq0 hμ κ p r l m (mulShift (tGrid j) l p) z =
          H (gridShiftEquiv hk l j) := fun j ↦ by
      dsimp only [H, tGrid]
      rw [gridPoint_shift hp.pow_eq_one hk t l j]
    simp_rw [hshift, Finset.sum_sub_distrib]
    rw [Equiv.sum_comp (gridShiftEquiv hk l) H, sub_self]
  rw [Finset.sum_eq_zero (fun l _ ↦ hcob l), add_zero]

/-- **Theorem `\ref{thm Lau}`, Part 1 (Sec. 6.2, eq. `\eqref{flat lp}`, L2063--2071)**: for every
`l : Fin r → ℤ`, the `WeightSpace`-valued Laurent polynomial `Q_{k l_1, ..., k l_r}(z)` is a flat
section of the multiplicative qKZ connection `K_m(z)` on `qkzDomain`. -/
theorem laurentSectionCoeff_flat {p q κ : ℂ} {k n r : ℕ}
    {Λ : Fin n → ℤ} {κHat : Fin r → ℕ} {Λ' : Fin n → ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hqk : q ^ k = 1)
    (hκHat : ∀ a : Fin r,
      p ^ κHat a = κ * q ^ (4 * (a.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m))
    (hΛ' : ∀ i : Fin n, p ^ Λ' i = q ^ ((r : ℤ) * Λ i))
    (l : Fin r → ℤ) (m : Fin n) {z : Fin n → ℂ}
    (hz : z ∈ qkzDomain q (fun i ↦ q ^ Λ i) p r) :
    laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) (mulShift z m p) =
      qkzOp (ne_zero_of_pow_eq_one_local hk hqk)
        (fun i ↦ zpow_ne_zero (Λ i) (ne_zero_of_pow_eq_one_local hk hqk)) κ p r m z
        (laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) z) := by
  classical
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one_local hk hqk
  have hμ : ∀ i : Fin n, q ^ Λ i ≠ 0 := fun i ↦ zpow_ne_zero (Λ i) hq0
  have hz0 : ∀ i : Fin n, z i ≠ 0 := hz.1
  have hz_shift0 : ∀ i : Fin n, mulShift z m p i ≠ 0 := fun i ↦ by
    by_cases h : i = m
    · subst h; rw [mulShift_same]; exact mul_ne_zero hp0 (hz0 i)
    · rw [mulShift_ne z h]; exact hz0 i
  let S : Finset (Fin r → ℤ) := laurentDivSupport p k q Λ κHat Λ'
  by_cases hlS : l ∈ S
  · obtain ⟨F, R, hFR⟩ := exists_avoidHyperplanes_subset_masterDomain (r := r) hp hk hz0 hμ
    let scaleK : (Fin r → ℤ) → (Fin r → ℤ) := fun u a ↦ (k : ℤ) * u a
    have hscale_inj : Function.Injective scaleK := fun u₁ u₂ heq ↦ funext fun a ↦ by
      have ha : (k : ℤ) * u₁ a = (k : ℤ) * u₂ a := congrFun heq a
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hk.ne') ha
    have hsum_eq : ∀ t ∈ avoidHyperplanes (r := r) F R,
        ∑ i ∈ S.image scaleK, (∏ a : Fin r, t a ^ i a) •
            laurentSectionCoeff p k q Λ κHat Λ' i (mulShift z m p) =
          ∑ i ∈ S.image scaleK, (∏ a : Fin r, t a ^ i a) •
            qkzOp hq0 hμ κ p r m z (laurentSectionCoeff p k q Λ κHat Λ' i z) := by
      intro t ht
      obtain ⟨htz, _, hsep⟩ := hFR t ht
      have hJ := laurentPeriodicSum_shift_z hp hk hqk hκHat hΛ' htz hz m
      rw [laurentPeriodicSum_eq_sum_laurentSectionCoeff hp hk q Λ κHat Λ' ht.1 hsep hz_shift0,
        laurentPeriodicSum_eq_sum_laurentSectionCoeff hp hk q Λ κHat Λ' ht.1 hsep hz0,
        map_smul, map_sum] at hJ
      have hkr : ((k : ℂ) ^ r) ≠ 0 := pow_ne_zero r (Nat.cast_ne_zero.mpr hk.ne')
      have hcancel := congrArg (((k : ℂ) ^ r)⁻¹ • ·) hJ
      simp only [smul_smul, inv_mul_cancel₀ hkr, one_smul, map_smul] at hcancel
      rw [Finset.sum_image (fun u₁ _ u₂ _ h ↦ hscale_inj h),
        Finset.sum_image (fun u₁ _ u₂ _ h ↦ hscale_inj h)]
      exact hcancel
    exact laurentSum_eq_of_avoidHyperplanes (S.image scaleK)
      (fun i ↦ laurentSectionCoeff p k q Λ κHat Λ' i (mulShift z m p))
      (fun i ↦ qkzOp hq0 hμ κ p r m z (laurentSectionCoeff p k q Λ κHat Λ' i z))
      F R hsum_eq (scaleK l) (Finset.mem_image_of_mem scaleK hlS)
  · have hnot : (fun a : Fin r ↦ (k : ℤ) * l a) ∉ laurentSectionSupport p k q Λ κHat Λ' := by
      intro hmem
      apply hlS
      dsimp only [S]; rw [laurentDivSupport_def]
      refine Finset.mem_image.mpr ⟨fun a ↦ (k : ℤ) * l a,
        Finset.mem_filter.mpr ⟨hmem, fun a ↦ dvd_mul_right (k : ℤ) (l a)⟩, funext fun a ↦ ?_⟩
      exact Int.mul_ediv_cancel_left (l a) (Int.natCast_ne_zero.mpr hk.ne')
    rw [laurentSectionCoeff_eq_zero_of_notMem p k q Λ κHat Λ' hnot (mulShift z m p),
      laurentSectionCoeff_eq_zero_of_notMem p k q Λ κHat Λ' hnot z, map_zero]

/-- `qkzGL` / `IsMulFlatSectionOn` formulation of Theorem `\ref{thm Lau}`, Part 1. -/
theorem isMulFlatSectionOn_laurentSectionCoeff {p q κ : ℂ} {k n r : ℕ}
    {Λ : Fin n → ℤ} {κHat : Fin r → ℕ} {Λ' : Fin n → ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hqk : q ^ k = 1) (hκk : κ ^ k = 1)
    (hκHat : ∀ a : Fin r,
      p ^ κHat a = κ * q ^ (4 * (a.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m))
    (hΛ' : ∀ i : Fin n, p ^ Λ' i = q ^ ((r : ℤ) * Λ i))
    (l : Fin r → ℤ) :
    IsMulFlatSectionOn p (qkzDomain q (fun i ↦ q ^ Λ i) p r)
      (qkzGL (ne_zero_of_pow_eq_one_local hk hqk)
        (fun i ↦ zpow_ne_zero (Λ i) (ne_zero_of_pow_eq_one_local hk hqk)) κ p r)
      (laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a)) := by
  intro z hz m
  rw [qkzGL_coe_of_mem _ _ (ne_zero_of_pow_eq_one_local hk hκk) (hp.ne_zero hk.ne') r m hz]
  exact laurentSectionCoeff_flat hp hk hqk hκHat hΛ' l m hz

/-- **Theorem `\ref{thm Lau}`, Part 2 (Sec. 6.2, L2072--2076)**: every Laurent-polynomial flat
section `Q_{k l_1, ..., k l_r}(z)` is an eigenvector of every qKZ monodromy operator
`\tilde K_m(z)` with eigenvalue `1`. -/
theorem laurentSectionCoeff_monodromy_eigen {p q κ : ℂ} {k n r : ℕ}
    {Λ : Fin n → ℤ} {κHat : Fin r → ℕ} {Λ' : Fin n → ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hqk : q ^ k = 1)
    (hκHat : ∀ a : Fin r,
      p ^ κHat a = κ * q ^ (4 * (a.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m))
    (hΛ' : ∀ i : Fin n, p ^ Λ' i = q ^ ((r : ℤ) * Λ i))
    (l : Fin r → ℤ) (m : Fin n) {z : Fin n → ℂ}
    (hz : z ∈ qkzDomain q (fun i ↦ q ^ Λ i) p r) :
    qkzMonodromyOp (ne_zero_of_pow_eq_one_local hk hqk)
        (fun i ↦ zpow_ne_zero (Λ i) (ne_zero_of_pow_eq_one_local hk hqk)) κ p k r m z
        (laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) z) =
      laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) z := by
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hinv := isMulShiftInvariant_qkzDomain (q := q) (μ := fun i ↦ q ^ Λ i) hp0 r
  have hstep : ∀ s : ℕ,
      qkzMonodromyOp (ne_zero_of_pow_eq_one_local hk hqk)
          (fun i ↦ zpow_ne_zero (Λ i) (ne_zero_of_pow_eq_one_local hk hqk)) κ p s r m z
          (laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) z) =
        laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a)
          (mulShift z m (p ^ s)) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [qkzMonodromyOp_succ, mul_apply_eq_comp, ih,
        ← laurentSectionCoeff_flat hp hk hqk hκHat hΛ' l m (hinv.mulShift_pow hz m s),
        mulShift_mulShift_same, pow_succ]
  simpa [hp.pow_eq_one] using hstep k

/-- **Theorem `\ref{thm Lau}` (Sec. 6.2, L2063--2077)** bundled under assumptions `\eqref{sc1}`:
there exist master-function exponents `κHat : Fin r → ℕ` and `Λ' : Fin n → ℕ` (`< k`) satisfying
the Section 6.1 root equations `p ^ κHat a = κ * q ^ (4 * a.1 + 2 - 2 * r - ∑ m, Λ m)` and
`p ^ Λ' m = q ^ (r * Λ m)` such that for every `l : Fin r → ℤ`, `Q_{k l}(z)` is a
Laurent-polynomial flat section of the qKZ connection and is fixed by every qKZ monodromy
operator `\tilde K_m(z)` (eigenvalue `1`). -/
theorem thm_laurent_flat_sections {p q κ : ℂ} {k n r : ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hqk : q ^ k = 1) (hκk : κ ^ k = 1) (Λ : Fin n → ℤ) :
    ∃ (κHat : Fin r → ℕ) (Λ' : Fin n → ℕ),
      (∀ a, κHat a < k) ∧ (∀ m, Λ' m < k) ∧
      (∀ a : Fin r, p ^ κHat a = κ * q ^ (4 * (a.1 : ℤ) + 2 - 2 * (r : ℤ) - ∑ m : Fin n, Λ m)) ∧
      (∀ m : Fin n, p ^ Λ' m = q ^ ((r : ℤ) * Λ m)) ∧
      (∀ (l : Fin r → ℤ) (m : Fin n) {z : Fin n → ℂ},
        z ∈ qkzDomain q (fun i ↦ q ^ Λ i) p r →
        laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) (mulShift z m p) =
          qkzOp (ne_zero_of_pow_eq_one_local hk hqk)
            (fun i ↦ zpow_ne_zero (Λ i) (ne_zero_of_pow_eq_one_local hk hqk)) κ p r m z
            (laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) z)) ∧
      (∀ (l : Fin r → ℤ) (m : Fin n) {z : Fin n → ℂ},
        z ∈ qkzDomain q (fun i ↦ q ^ Λ i) p r →
        qkzMonodromyOp (ne_zero_of_pow_eq_one_local hk hqk)
            (fun i ↦ zpow_ne_zero (Λ i) (ne_zero_of_pow_eq_one_local hk hqk)) κ p k r m z
            (laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) z) =
          laurentSectionCoeff p k q Λ κHat Λ' (fun a ↦ (k : ℤ) * l a) z) := by
  obtain ⟨κHat, Λ', hκHatLt, hΛ'Lt, hκHat, hΛ'⟩ :=
    exists_laurentMasterParams (r := r) hp hk hqk hκk Λ
  exact ⟨κHat, Λ', hκHatLt, hΛ'Lt, hκHat, hΛ',
    fun l m {_} hz ↦ laurentSectionCoeff_flat hp hk hqk hκHat hΛ' l m hz,
    fun l m {_} hz ↦ laurentSectionCoeff_monodromy_eigen hp hk hqk hκHat hΛ' l m hz⟩

end TheoremLau

/-! ### Part 3: Section 6.2 Example (`r = 1`, `Λ_i = 1`, L2111--2125) -/

section ExampleSection62

private def SupportTIn {n : ℕ} (P : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ)))
    (a b : ℤ) : Prop :=
  ∀ e ∈ P.coeff.support, a ≤ e.1 0 ∧ e.1 0 ≤ b

private theorem supportTIn_one {n : ℕ} :
    SupportTIn (1 : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))) 0 0 := fun e he ↦ by
  have h1 : e = (0, 0) := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  subst h1; simp

private theorem supportTIn_laurentConst {n : ℕ} (c : ℂ) :
    SupportTIn (laurentConst (r := 1) (n := n) c) 0 0 := fun e he ↦ by
  rw [laurentConst_def] at he
  have h1 : e = (0, 0) := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  subst h1; simp

private theorem supportTIn_laurentT {n : ℕ} (d : ℤ) :
    SupportTIn (laurentT (r := 1) (n := n) 0 d) d d := fun e he ↦ by
  rw [laurentT_def] at he
  have h1 : e = (Pi.single 0 d, 0) := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  subst h1; simp

private theorem supportTIn_laurentZ {n : ℕ} (m : Fin n) (d : ℤ) :
    SupportTIn (laurentZ (r := 1) (n := n) m d) 0 0 := fun e he ↦ by
  rw [laurentZ_def] at he
  have h1 : e = (0, Pi.single m d) := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  subst h1; simp

private theorem supportTIn_mono {n : ℕ} {P : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))}
    {a₁ b₁ a₂ b₂ : ℤ} (h : SupportTIn P a₁ b₁) (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    SupportTIn P a₂ b₂ := fun e he ↦ ⟨le_trans ha (h e he).1, le_trans (h e he).2 hb⟩

private theorem supportTIn_sub {n : ℕ} {P Q : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))}
    {a b : ℤ} (hP : SupportTIn P a b) (hQ : SupportTIn Q a b) : SupportTIn (P - Q) a b :=
  fun e he ↦ (Finset.mem_union.mp (Finsupp.support_sub he)).elim (hP e) (hQ e)

private theorem supportTIn_mul {n : ℕ} {P Q : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))}
    {a₁ b₁ a₂ b₂ : ℤ} (hP : SupportTIn P a₁ b₁) (hQ : SupportTIn Q a₂ b₂) :
    SupportTIn (P * Q) (a₁ + a₂) (b₁ + b₂) := by
  classical
  intro e he
  have hne : (P * Q).coeff e ≠ 0 := Finsupp.mem_support_iff.mp he
  rw [AddMonoidAlgebra.coeff_mul] at hne
  obtain ⟨e₁, he₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨e₂, he₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  have heq : e₁ + e₂ = e := by by_contra hc; simp [hc] at h2
  rw [← heq]
  exact ⟨add_le_add (hP e₁ he₁).1 (hQ e₂ he₂).1, add_le_add (hP e₁ he₁).2 (hQ e₂ he₂).2⟩

private theorem supportTIn_pow {n : ℕ} {P : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))}
    {a b : ℤ} (hP : SupportTIn P a b) (k : ℕ) :
    SupportTIn (P ^ k) ((k : ℤ) * a) ((k : ℤ) * b) := by
  induction k with
  | zero => simpa using supportTIn_one (n := n)
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, one_mul]
    exact supportTIn_mul ih hP

private theorem supportTIn_prod {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))) (a b : ι → ℤ)
    (hf : ∀ x ∈ s, SupportTIn (f x) (a x) (b x)) :
    SupportTIn (∏ x ∈ s, f x) (∑ x ∈ s, a x) (∑ x ∈ s, b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportTIn_one (n := n)
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Finset.sum_insert hxs]
    exact supportTIn_mul (hf x (Finset.mem_insert_self x s))
      (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

private theorem laurentCoeffT_mul_top {n : ℕ}
    {P Q : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))} {a₁ b₁ a₂ b₂ : ℤ}
    (hP : SupportTIn P a₁ b₁) (hQ : SupportTIn Q a₂ b₂) :
    laurentCoeffT (P * Q) (fun _ ↦ b₁ + b₂) =
      laurentCoeffT P (fun _ ↦ b₁) * laurentCoeffT Q (fun _ ↦ b₂) := by
  classical
  ext v
  rw [laurentCoeffT_coeff, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
  change (∑ e₁ ∈ P.coeff.support, ∑ e₂ ∈ Q.coeff.support,
        if e₁ + e₂ = (fun _ ↦ b₁ + b₂, v) then P.coeff e₁ * Q.coeff e₂ else 0) =
      ∑ w₁ ∈ (laurentCoeffT P (fun _ ↦ b₁)).coeff.support,
        ∑ w₂ ∈ (laurentCoeffT Q (fun _ ↦ b₂)).coeff.support,
          if w₁ + w₂ = v then
            (laurentCoeffT P (fun _ ↦ b₁)).coeff w₁ * (laurentCoeffT Q (fun _ ↦ b₂)).coeff w₂
          else 0
  have hsumL : (∑ e₁ ∈ P.coeff.support, ∑ e₂ ∈ Q.coeff.support,
        if e₁ + e₂ = (fun _ ↦ b₁ + b₂, v) then P.coeff e₁ * Q.coeff e₂ else 0) =
      ∑ e₁ ∈ P.coeff.support.filter (fun e ↦ e.1 = fun _ ↦ b₁),
        ∑ e₂ ∈ Q.coeff.support.filter (fun e ↦ e.1 = fun _ ↦ b₂),
          if e₁.2 + e₂.2 = v then P.coeff e₁ * Q.coeff e₂ else 0 := by
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
    by_cases h1 : e₁.1 = fun _ ↦ b₁
    · simp only [h1, ↓reduceIte]; refine Finset.sum_congr rfl fun e₂ he₂ ↦ ?_
      by_cases h2 : e₂.1 = fun _ ↦ b₂
      · simp only [h2, ↓reduceIte]
        have hiff : e₁ + e₂ = (fun _ ↦ b₁ + b₂, v) ↔ e₁.2 + e₂.2 = v :=
          ⟨congrArg Prod.snd, fun h ↦ Prod.ext (funext fun x ↦ by
            fin_cases x; simp [congrFun h1 0, congrFun h2 0]) h⟩
        simp [hiff]
      · simp only [h2, ↓reduceIte]
        have hne : e₁ + e₂ ≠ (fun _ ↦ b₁ + b₂, v) := fun heq ↦ by
          have h0 := congrFun (congrArg Prod.fst heq) 0
          have h10 : e₁.1 0 = b₁ := congrFun h1 0
          exact h2 (funext fun x ↦ by
            have hx : x = 0 := Subsingleton.elim x 0; subst hx
            simp only [Prod.fst_add, Pi.add_apply] at h0; omega)
        simp [hne]
    · simp only [h1, ↓reduceIte]; refine Finset.sum_eq_zero fun e₂ he₂ ↦ ?_
      have hne : e₁ + e₂ ≠ (fun _ ↦ b₁ + b₂, v) := fun heq ↦ by
        have h0 := congrFun (congrArg Prod.fst heq) 0
        have hb1 := (hP e₁ he₁).2; have hb2 := (hQ e₂ he₂).2
        exact h1 (funext fun x ↦ by
          have hx : x = 0 := Subsingleton.elim x 0; subst hx
          simp only [Prod.fst_add, Pi.add_apply] at h0; omega)
      simp [hne]
  have hbij : ∀ (R : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))) (b : ℤ)
      (g : (Fin n → ℤ) → ℂ → ℂ),
      (∑ w ∈ (laurentCoeffT R (fun _ ↦ b)).coeff.support,
        g w ((laurentCoeffT R (fun _ ↦ b)).coeff w)) =
        ∑ e ∈ R.coeff.support.filter (fun e ↦ e.1 = fun _ ↦ b), g e.2 (R.coeff e) :=
    fun R b g ↦ (Finset.sum_bij (fun e _ ↦ e.2)
      (fun e he ↦ Finsupp.mem_support_iff.mpr (by
        rw [laurentCoeffT_coeff, show (fun _ ↦ b, e.2) = e from
          Prod.ext (Finset.mem_filter.mp he).2.symm rfl]
        exact Finsupp.mem_support_iff.mp (Finset.mem_filter.mp he).1))
      (fun e₁ he₁ e₂ he₂ h ↦ Prod.ext
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm) h)
      (fun w hw ↦ ⟨(fun _ ↦ b, w), Finset.mem_filter.mpr
        ⟨Finsupp.mem_support_iff.mpr (by
          simpa [laurentCoeffT_coeff] using Finsupp.mem_support_iff.mp hw), rfl⟩, rfl⟩)
      (fun e he ↦ by
        rw [laurentCoeffT_coeff, show (fun _ ↦ b, e.2) = e from
          Prod.ext (Finset.mem_filter.mp he).2.symm rfl])).symm
  rw [hsumL, hbij P b₁ (fun w₁ c₁ ↦ ∑ w₂ ∈ (laurentCoeffT Q (fun _ ↦ b₂)).coeff.support,
    if w₁ + w₂ = v then c₁ * (laurentCoeffT Q (fun _ ↦ b₂)).coeff w₂ else 0)]
  exact Finset.sum_congr rfl fun e₁ _ ↦ (hbij Q b₂ (fun w₂ c₂ ↦
    if e₁.2 + w₂ = v then P.coeff e₁ * c₂ else 0)).symm

private theorem laurentCoeffT_prod_top {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))) (a b : ι → ℤ)
    (hf : ∀ x ∈ s, SupportTIn (f x) (a x) (b x)) :
    laurentCoeffT (∏ x ∈ s, f x) (fun _ ↦ ∑ x ∈ s, b x) =
      ∏ x ∈ s, laurentCoeffT (f x) (fun _ ↦ b x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext v; rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty, laurentCoeffT_coeff]
    change (AddMonoidAlgebra.single ((0 : Fin 1 → ℤ), (0 : Fin n → ℤ)) (1 : ℂ)).coeff
      ((fun _ ↦ 0), v) = (AddMonoidAlgebra.single (0 : Fin n → ℤ) (1 : ℂ)).coeff v
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff, funext_iff]
  | insert x s hxs ih =>
    rw [Finset.prod_insert hxs, Finset.sum_insert hxs, Finset.prod_insert hxs,
      laurentCoeffT_mul_top (hf x (Finset.mem_insert_self x s))
        (supportTIn_prod s f a b fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)),
      ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy)]

private theorem laurentCoeffT_pow_top {n : ℕ}
    {P : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))} {a b : ℤ}
    (hP : SupportTIn P a b) (k : ℕ) :
    laurentCoeffT (P ^ k) (fun _ ↦ (k : ℤ) * b) = (laurentCoeffT P (fun _ ↦ b)) ^ k := by
  simpa [Finset.prod_const, Finset.sum_const, nsmul_eq_mul] using
    laurentCoeffT_prod_top (Finset.range k) (fun _ ↦ P) (fun _ ↦ a) (fun _ ↦ b) (fun _ _ ↦ hP)

private theorem laurentCoeffT_linear_t {n : ℕ} (A B : ℂ) (j : Fin n) :
    let L : AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ)) :=
      laurentConst A - laurentConst B * (laurentT 0 1 * laurentZ j (-1))
    SupportTIn L 0 1 ∧
      laurentCoeffT L (fun _ ↦ 1) = AddMonoidAlgebra.single (Pi.single j (-1)) (-B) := by
  intro L
  have h1 : SupportTIn (laurentConst (r := 1) (n := n) A) 0 0 := supportTIn_laurentConst A
  have h2 :
      SupportTIn (laurentConst (r := 1) (n := n) B * (laurentT 0 1 * laurentZ j (-1))) 1 1 := by
    simpa using supportTIn_mul (supportTIn_laurentConst B)
      (supportTIn_mul (supportTIn_laurentT 1) (supportTIn_laurentZ j (-1)))
  refine ⟨supportTIn_sub (supportTIn_mono h1 le_rfl (by omega))
    (supportTIn_mono h2 (by omega) le_rfl), ?_⟩
  ext v; rw [laurentCoeffT_coeff]
  change (laurentConst (r := 1) (n := n) A).coeff ((fun _ ↦ 1), v) -
      (laurentConst (r := 1) (n := n) B * (laurentT 0 1 * laurentZ j (-1))).coeff
        ((fun _ ↦ 1), v) =
    (AddMonoidAlgebra.single (Pi.single j (-1)) (-B)).coeff v
  have hA0 : (laurentConst (r := 1) (n := n) A).coeff ((fun _ ↦ 1), v) = 0 := by
    by_contra hne; have h0 := (h1 _ (Finsupp.mem_support_iff.mpr hne)).2; norm_num at h0
  have hB : (laurentConst (r := 1) (n := n) B * (laurentT 0 1 * laurentZ j (-1))) =
      AddMonoidAlgebra.single ((fun _ ↦ 1), Pi.single j (-1)) B := by
    simp only [laurentConst_def, laurentT_def, laurentZ_def, AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext x <;> [fin_cases x; skip] <;> simp
    · ring
  rw [hA0, zero_sub, hB]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff, true_and]
  split_ifs <;> simp

private theorem weightMasterPoly_r1_eq (p : ℂ) (k : ℕ) (q : ℂ) {n : ℕ} (Λ : Fin n → ℤ)
    (κHat : Fin 1 → ℕ) (Λ' : Fin n → ℕ) (i : Fin n) :
    weightMasterPoly p k q Λ κHat Λ' (finEquivWeightIdxOne n i) =
      (laurentT 0 1) ^ κHat 0 * (∏ j : Fin n, (laurentZ j 1) ^ Λ' j) *
      (∏ j : Fin n, qPochGPoly p (laurentConst (q ^ (-Λ j)) * (laurentT 0 1 * laurentZ j (-1)))
        (cBar p k (q ^ (2 * Λ j)))) *
      weightSiteFactorPoly (fun j ↦ q ^ Λ j) i 0 := by
  have hprod1 : ∀ (F : Fin 1 → Fin 1 → AddMonoidAlgebra ℂ ((Fin 1 → ℤ) × (Fin n → ℤ))),
      (∏ l : Fin 1, ∏ i ∈ Finset.univ.filter (· < l), F l i) = 1 := fun F ↦
    Finset.prod_eq_one fun l _ ↦ Finset.prod_eq_one fun j hj ↦
      absurd (Finset.mem_filter.mp hj).2 (by fin_cases l; fin_cases j; simp)
  have hqprod : (∏ j : Fin n, q ^ ((finEquivWeightIdxOne n i).1 j *
      ((finEquivWeightIdxOne n i).1 j - 1))) = 1 := Finset.prod_eq_one fun j _ ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [Pi.single_eq_of_ne hji]
  let f0 : WeightAssign (finEquivWeightIdxOne n i) := ⟨fun _ ↦ i, fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp
    · simp [Ne.symm hji]⟩
  have hsum : (∑ f : WeightAssign (finEquivWeightIdxOne n i),
      (∏ j : Fin 1, weightSiteFactorPoly (fun m ↦ q ^ Λ m) (f.1 j) j) *
        ∏ l : Fin 1, ∏ j ∈ Finset.univ.filter (· < l),
          if f.1 l < f.1 j then 1 - laurentConst (q ^ 2) * (laurentT l 1 * laurentT j (-1))
          else if f.1 j < f.1 l then laurentConst (q ^ 2) - laurentT l 1 * laurentT j (-1)
          else 1 - laurentT l 1 * laurentT j (-1)) =
      weightSiteFactorPoly (fun j ↦ q ^ Λ j) i 0 := by
    rw [Finset.sum_eq_single f0]
    · rw [hprod1, mul_one]; simp [f0]
    · intro f _ hne; exfalso; apply hne; apply Subtype.ext; funext j; fin_cases j
      have hc := f.2 i; simp only [finEquivWeightIdxOne_apply, Pi.single_eq_same] at hc
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (hc ▸ Nat.one_pos)
      fin_cases u; exact (Finset.mem_filter.mp hu).2
    · intro h; exact absurd (Finset.mem_univ f0) h
  rw [weightMasterPoly_def, laurentMasterPolyCore_def, hqprod, laurentConst_one, mul_one, hsum,
    hprod1, mul_one]
  simp

/-- Parameter verification for Section 6.2 Example (L2111--2114): `κ = p^{m'} q^n` gives
`p^{m'} = κ q^{-n}` (`4 * 0 + 2 - 2 * 1 - n = -n`) and `q^2 = p^m` (`1 ≤ m < k`, i.e.,
`m ∈ {0, ..., k - 1}, m ≠ 0`) gives `\bar(q^2) = m - 1`. -/
theorem example_params {p q κ : ℂ} {k n m m' : ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k)
    (hqk : q ^ k = 1) (hm1 : 1 ≤ m) (hmk : m < k) (hq2 : q ^ 2 = p ^ m)
    (hκ : κ = p ^ m' * q ^ n) :
    (∀ l : Fin 1,
      p ^ m' = κ * q ^ (4 * (l.1 : ℤ) + 2 - 2 * (1 : ℤ) - ∑ _j : Fin n, (1 : ℤ))) ∧
      cBar p k (q ^ (2 * (1 : ℤ))) = m - 1 := by
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one_local hk hqk
  refine ⟨?_, ?_⟩
  · intro l
    have hexp : 4 * (l.1 : ℤ) + 2 - 2 * (1 : ℤ) - ∑ _j : Fin n, (1 : ℤ) = -(n : ℤ) := by simp
    rw [hexp, hκ, mul_assoc, ← zpow_natCast q n, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero,
      mul_one]
  · rw [mul_one, show q ^ (2 : ℤ) = q ^ 2 by norm_cast, hq2]
    exact cBar_pow_of_pos_lt hp hk hm1 hmk

private theorem example_weightMasterPoly_support_and_top {p q : ℂ} {k n m m' : ℕ}
    {Λ' : Fin n → ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1)
    (hm1 : 1 ≤ m) (hmk : m < k) (hq2 : q ^ 2 = p ^ m) (i : Fin n) :
    let P :=
      weightMasterPoly p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
        (finEquivWeightIdxOne n i)
    SupportTIn P ((m' : ℤ) + 1) ((m * n + m' : ℕ) : ℤ) ∧
      ∀ {z : Fin n → ℂ} (hz : ∀ j, z j ≠ 0),
        evalLaurentZ hz (laurentCoeffT P (fun _ ↦ ((m * n + m' : ℕ) : ℤ))) ≠ 0 := by
  have hp0 : p ≠ 0 := hp.ne_zero hk.ne'
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one_local hk hqk
  have hcbar : cBar p k (q ^ (2 * (1 : ℤ))) = m - 1 := by
    rw [mul_one, show q ^ (2 : ℤ) = q ^ 2 by norm_cast, hq2]
    exact cBar_pow_of_pos_lt hp hk hm1 hmk
  intro P
  have hPeq : P = (laurentT 0 1) ^ m' * (∏ j : Fin n, (laurentZ j 1) ^ Λ' j) *
      (∏ j : Fin n,
        qPochGPoly p (laurentConst (q ^ (-1 : ℤ)) * (laurentT 0 1 * laurentZ j (-1))) (m - 1)) *
      weightSiteFactorPoly (fun _ ↦ q ^ (1 : ℤ)) i 0 := by
    dsimp only [P]
    rw [weightMasterPoly_r1_eq, hcbar]
  have hF1 : SupportTIn ((laurentT (r := 1) (n := n) 0 1) ^ m') (m' : ℤ) (m' : ℤ) := by
    simpa using supportTIn_pow (supportTIn_laurentT (n := n) 1) m'
  have hF2 : SupportTIn (∏ j : Fin n, (laurentZ (r := 1) (n := n) j 1) ^ Λ' j) 0 0 := by
    simpa using supportTIn_prod Finset.univ
      (fun j : Fin n ↦ (laurentZ (r := 1) (n := n) j 1) ^ Λ' j) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun j _ ↦ by simpa using supportTIn_pow (supportTIn_laurentZ (n := n) j 1) (Λ' j))
  have hPoch : ∀ j : Fin n,
      SupportTIn (qPochGPoly p (laurentConst (q ^ (-1 : ℤ)) * (laurentT 0 1 * laurentZ j (-1)))
        (m - 1)) 0 ((m - 1 : ℕ) : ℤ) ∧
      ∀ {z : Fin n → ℂ} (hz : ∀ l, z l ≠ 0),
        evalLaurentZ hz (laurentCoeffT
          (qPochGPoly p (laurentConst (q ^ (-1 : ℤ)) * (laurentT 0 1 * laurentZ j (-1))) (m - 1))
          (fun _ ↦ ((m - 1 : ℕ) : ℤ))) ≠ 0 := fun j ↦ by
    have hfac : ∀ a ∈ Finset.range (m - 1),
        let L := 1 - laurentConst (p ^ (a + 1)) *
          (laurentConst (q ^ (-1 : ℤ)) * (laurentT (r := 1) (n := n) 0 1 * laurentZ j (-1)))
        SupportTIn L 0 1 ∧ laurentCoeffT L (fun _ ↦ 1) =
          AddMonoidAlgebra.single (Pi.single j (-1)) (-(p ^ (a + 1) * q ^ (-1 : ℤ))) :=
      fun a _ ↦ by
        rw [show (1 - laurentConst (p ^ (a + 1)) *
              (laurentConst (q ^ (-1 : ℤ)) *
                (laurentT (r := 1) (n := n) 0 1 * laurentZ j (-1)))) =
            laurentConst (1 : ℂ) -
              laurentConst (p ^ (a + 1) * q ^ (-1 : ℤ)) * (laurentT 0 1 * laurentZ j (-1)) by
          rw [← laurentConst_one, ← mul_assoc]
          congr 2; simp [laurentConst_def, AddMonoidAlgebra.single_mul_single]]
        exact laurentCoeffT_linear_t 1 (p ^ (a + 1) * q ^ (-1 : ℤ)) j
    have hsupp := supportTIn_prod (Finset.range (m - 1)) _ (fun _ ↦ 0) (fun _ ↦ 1)
      (fun a ha ↦ (hfac a ha).1)
    have htop := laurentCoeffT_prod_top (Finset.range (m - 1)) _ (fun _ ↦ 0) (fun _ ↦ 1)
      (fun a ha ↦ (hfac a ha).1)
    simp only [Finset.sum_const, Finset.card_range, smul_zero, nsmul_eq_mul, mul_one] at hsupp htop
    refine ⟨by rwa [qPochGPoly_def], fun {z} hz ↦ ?_⟩
    rw [qPochGPoly_def, htop, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_
    rw [(hfac a ha).2, evalLaurentZ_single]
    exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hp0) (zpow_ne_zero (-1) hq0)))
      (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hz l))
  have hF3 : SupportTIn (∏ j : Fin n,
      qPochGPoly p (laurentConst (q ^ (-1 : ℤ)) * (laurentT 0 1 * laurentZ j (-1))) (m - 1))
      0 ((n * (m - 1) : ℕ) : ℤ) := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] using
      supportTIn_prod Finset.univ (fun j : Fin n ↦ qPochGPoly p
        (laurentConst (q ^ (-1 : ℤ)) * (laurentT 0 1 * laurentZ j (-1))) (m - 1))
        (fun _ ↦ 0) (fun _ ↦ ((m - 1 : ℕ) : ℤ)) (fun j _ ↦ (hPoch j).1)
  have hlt_card :
      (Finset.univ.filter (· < i)).card + (Finset.univ.filter (i < ·)).card + 1 = n := by
    have hunion :
        Finset.univ.filter (· < i) ∪ Finset.univ.filter (i < ·) = Finset.univ.erase i := by
      ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, and_true]
      exact ⟨fun h ↦ h.elim ne_of_lt ne_of_gt, lt_or_gt_of_ne⟩
    have hdisj : Disjoint (Finset.univ.filter (· < i)) (Finset.univ.filter (i < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      at hcard
    have := Nat.zero_lt_of_lt i.2; omega
  have hW_head : SupportTIn (laurentT (r := 1) (n := n) 0 1 * laurentZ i (-1)) 1 1 := by
    simpa using supportTIn_mul (supportTIn_laurentT (n := n) 1) (supportTIn_laurentZ i (-1))
  have hW_lt : SupportTIn (∏ i' ∈ Finset.univ.filter (· < i),
      (1 - laurentConst (q ^ (1 : ℤ)) * (laurentT (r := 1) (n := n) 0 1 * laurentZ i' (-1))))
      0 ((Finset.univ.filter (· < i)).card : ℤ) := by
    simpa [Finset.sum_const, nsmul_eq_mul, laurentConst_one] using
      supportTIn_prod (Finset.univ.filter (· < i))
        (fun i' ↦ laurentConst (1 : ℂ) -
          laurentConst (q ^ (1 : ℤ)) * (laurentT (r := 1) (n := n) 0 1 * laurentZ i' (-1)))
        (fun _ ↦ 0) (fun _ ↦ (1 : ℤ)) (fun i' _ ↦ (laurentCoeffT_linear_t 1 (q ^ (1 : ℤ)) i').1)
  have hW_gt : SupportTIn (∏ i'' ∈ Finset.univ.filter (i < ·),
      (laurentConst (q ^ (1 : ℤ)) - laurentT (r := 1) (n := n) 0 1 * laurentZ i'' (-1)))
      0 ((Finset.univ.filter (i < ·)).card : ℤ) := by
    simpa [Finset.sum_const, nsmul_eq_mul, laurentConst_one] using
      supportTIn_prod (Finset.univ.filter (i < ·))
        (fun i'' ↦ laurentConst (q ^ (1 : ℤ)) -
          laurentConst (1 : ℂ) * (laurentT (r := 1) (n := n) 0 1 * laurentZ i'' (-1)))
        (fun _ ↦ 0) (fun _ ↦ (1 : ℤ)) (fun i'' _ ↦ (laurentCoeffT_linear_t (q ^ (1 : ℤ)) 1 i'').1)
  have hW_supp : SupportTIn (weightSiteFactorPoly (fun _ ↦ q ^ (1 : ℤ)) i 0) 1 (n : ℤ) := by
    rw [weightSiteFactorPoly_def]
    have h := supportTIn_mul (supportTIn_mul hW_head hW_lt) hW_gt
    convert h using 1 <;> omega
  have hdeg_eq :
      (m' : ℤ) + 0 + ((n * (m - 1) : ℕ) : ℤ) + (n : ℤ) = ((m * n + m' : ℕ) : ℤ) := by
    have hnat : n * (m - 1) + n = m * n := by
      have : n * (m - 1) + n = n * (m - 1 + 1) := by ring
      rw [this, Nat.sub_add_cancel hm1, mul_comm]
    omega
  refine ⟨?_, fun {z} hz ↦ ?_⟩
  · rw [hPeq]
    have h := supportTIn_mul (supportTIn_mul (supportTIn_mul hF1 hF2) hF3) hW_supp
    have hlo : (m' : ℤ) + 0 + 0 + 1 = (m' : ℤ) + 1 := by omega
    rwa [hlo, hdeg_eq] at h
  · rw [hPeq, ← hdeg_eq,
      laurentCoeffT_mul_top (supportTIn_mul (supportTIn_mul hF1 hF2) hF3) hW_supp,
      laurentCoeffT_mul_top (supportTIn_mul hF1 hF2) hF3,
      laurentCoeffT_mul_top hF1 hF2, map_mul, map_mul, map_mul]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · have ht1 : laurentCoeffT (laurentT (r := 1) (n := n) 0 1) (fun _ ↦ 1) = 1 := by
        ext v; rw [laurentCoeffT_coeff, laurentT_def]
        have hpi : (Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ) = fun _ ↦ 1 :=
          funext fun x ↦ by fin_cases x; simp
        change (AddMonoidAlgebra.single ((Pi.single (0 : Fin 1) (1 : ℤ) : Fin 1 → ℤ),
            (0 : Fin n → ℤ)) (1 : ℂ)).coeff ((fun _ ↦ 1), v) =
          (AddMonoidAlgebra.single (0 : Fin n → ℤ) (1 : ℂ)).coeff v
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff, hpi]
      rw [show (m' : ℤ) = (m' : ℤ) * 1 by ring,
        laurentCoeffT_pow_top (supportTIn_laurentT (n := n) 1) m', ht1, one_pow, map_one]
      exact one_ne_zero
    · have h0 : (0 : ℤ) = ∑ _j : Fin n, (0 : ℤ) := by simp
      rw [h0, laurentCoeffT_prod_top Finset.univ
        (fun j : Fin n ↦ (laurentZ (r := 1) (n := n) j 1) ^ Λ' j) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun j _ ↦ by simpa using supportTIn_pow (supportTIn_laurentZ (n := n) j 1) (Λ' j)),
        map_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
      rw [show (0 : ℤ) = (Λ' j : ℤ) * 0 by ring,
        laurentCoeffT_pow_top (supportTIn_laurentZ (n := n) j 1) (Λ' j), map_pow]
      have hz1 : laurentCoeffT (laurentZ (r := 1) (n := n) j 1) (fun _ ↦ 0) =
          AddMonoidAlgebra.single (Pi.single j 1) (1 : ℂ) := by
        ext v; rw [laurentCoeffT_coeff, laurentZ_def]
        simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff, funext_iff]
      rw [hz1, evalLaurentZ_single]
      exact pow_ne_zero _ (mul_ne_zero one_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hz l)))
    · have hn : ((n * (m - 1) : ℕ) : ℤ) = ∑ _j : Fin n, ((m - 1 : ℕ) : ℤ) := by
        simp [Finset.sum_const]
      rw [hn, laurentCoeffT_prod_top Finset.univ _ (fun _ ↦ 0) (fun _ ↦ ((m - 1 : ℕ) : ℤ))
        (fun j _ ↦ (hPoch j).1), map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hPoch j).2 hz
    · rw [weightSiteFactorPoly_def,
        show (n : ℤ) = (1 + ((Finset.univ.filter (· < i)).card : ℤ)) +
          ((Finset.univ.filter (i < ·)).card : ℤ) by omega,
        laurentCoeffT_mul_top (supportTIn_mul hW_head hW_lt) hW_gt,
        laurentCoeffT_mul_top hW_head hW_lt, map_mul, map_mul]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · have hhead : laurentCoeffT (laurentT (r := 1) (n := n) 0 1 * laurentZ i (-1))
            (fun _ ↦ 1) = AddMonoidAlgebra.single (Pi.single i (-1)) (1 : ℂ) := by
          ext v; rw [laurentCoeffT_coeff]
          simp only [laurentT_def, laurentZ_def, AddMonoidAlgebra.single_mul_single,
            AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Prod.ext_iff]
          have hpi : (Pi.single (0 : Fin 1) (1 : ℤ) + 0 : Fin 1 → ℤ) = fun _ ↦ 1 :=
            funext fun x ↦ by fin_cases x; simp
          simp [hpi]
        rw [hhead, evalLaurentZ_single]
        exact mul_ne_zero one_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hz l))
      · have hrew1 : (∏ i' ∈ Finset.univ.filter (· < i),
              (1 - laurentConst (q ^ (1 : ℤ)) *
                (laurentT (r := 1) (n := n) 0 1 * laurentZ i' (-1)))) =
            ∏ i' ∈ Finset.univ.filter (· < i),
              (laurentConst (1 : ℂ) -
                laurentConst (q ^ (1 : ℤ)) *
                  (laurentT (r := 1) (n := n) 0 1 * laurentZ i' (-1))) :=
          Finset.prod_congr rfl fun _ _ ↦ by rw [laurentConst_one]
        have hsum1 : ((Finset.univ.filter (· < i)).card : ℤ) =
            ∑ _i' ∈ Finset.univ.filter (· < i), (1 : ℤ) := by simp
        rw [hrew1, hsum1, laurentCoeffT_prod_top (Finset.univ.filter (· < i)) _ (fun _ ↦ 0)
          (fun _ ↦ 1) (fun i' _ ↦ (laurentCoeffT_linear_t 1 (q ^ (1 : ℤ)) i').1), map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun i' _ ↦ ?_
        rw [(laurentCoeffT_linear_t 1 (q ^ (1 : ℤ)) i').2, evalLaurentZ_single]
        exact mul_ne_zero (neg_ne_zero.mpr (zpow_ne_zero 1 hq0))
          (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hz l))
      · have hrew2 : (∏ i'' ∈ Finset.univ.filter (i < ·),
              (laurentConst (q ^ (1 : ℤ)) -
                laurentT (r := 1) (n := n) 0 1 * laurentZ i'' (-1))) =
            ∏ i'' ∈ Finset.univ.filter (i < ·),
              (laurentConst (q ^ (1 : ℤ)) -
                laurentConst (1 : ℂ) * (laurentT (r := 1) (n := n) 0 1 * laurentZ i'' (-1))) :=
          Finset.prod_congr rfl fun _ _ ↦ by rw [laurentConst_one, one_mul]
        have hsum2 : ((Finset.univ.filter (i < ·)).card : ℤ) =
            ∑ _i'' ∈ Finset.univ.filter (i < ·), (1 : ℤ) := by simp
        rw [hrew2, hsum2, laurentCoeffT_prod_top (Finset.univ.filter (i < ·)) _ (fun _ ↦ 0)
          (fun _ ↦ 1) (fun i'' _ ↦ (laurentCoeffT_linear_t (q ^ (1 : ℤ)) 1 i'').1), map_prod]
        refine Finset.prod_ne_zero_iff.mpr fun i'' _ ↦ ?_
        rw [(laurentCoeffT_linear_t (q ^ (1 : ℤ)) 1 i'').2, evalLaurentZ_single]
        exact mul_ne_zero (neg_ne_zero.mpr one_ne_zero)
          (Finset.prod_ne_zero_iff.mpr fun l _ ↦ zpow_ne_zero _ (hz l))

/-- In Section 6.2 Example (`r = 1, Λ_i = 1, q^2 = p^m` with `1 ≤ m < k`, `κ = p^{m'} q^n` with
`m' < k`), every `t`-exponent in `weightMasterPoly` lies in `[m' + 1, m * n + m']`. -/
theorem example_weightMasterPoly_support_bounds {p q : ℂ} {k n m m' : ℕ} {Λ' : Fin n → ℕ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1)
    (hm1 : 1 ≤ m) (hmk : m < k) (hq2 : q ^ 2 = p ^ m) (idx : WeightIdx n 1)
    {e : (Fin 1 → ℤ) × (Fin n → ℤ)}
    (he : e ∈ (weightMasterPoly p k q (fun _ : Fin n ↦ (1 : ℤ))
      (fun _ : Fin 1 ↦ m') Λ' idx).coeff.support) :
    (m' : ℤ) + 1 ≤ e.1 0 ∧ e.1 0 ≤ ((m * n + m' : ℕ) : ℤ) := by
  let i := (finEquivWeightIdxOne n).symm idx
  rw [← (finEquivWeightIdxOne n).apply_symm_apply idx] at he
  exact (example_weightMasterPoly_support_and_top hp hk hqk hm1 hmk hq2 i).1 e he

/-- In Section 6.2 Example, `Q_d(z) = 0` for every exponent `d ∉ [m' + 1, m * n + m']`. -/
theorem example_laurentSectionCoeff_eq_zero_of_notMem_Icc {p q : ℂ} {k n m m' : ℕ}
    {Λ' : Fin n → ℕ} (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1)
    (hm1 : 1 ≤ m) (hmk : m < k) (hq2 : q ^ 2 = p ^ m) (d : Fin 1 → ℤ)
    (hd : d 0 < (m' : ℤ) + 1 ∨ ((m * n + m' : ℕ) : ℤ) < d 0) (z : Fin n → ℂ) :
    laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ' d z = 0 := by
  apply laurentSectionCoeff_eq_zero_of_notMem; intro hmem
  rw [laurentSectionSupport_def] at hmem
  obtain ⟨idx, _, hidx⟩ := Finset.mem_biUnion.mp hmem
  obtain ⟨e, he, hed⟩ := Finset.mem_image.mp hidx
  have hb := example_weightMasterPoly_support_bounds hp hk hqk hm1 hmk hq2 idx he
  rw [hed] at hb; omega

/-- In Section 6.2 Example, the top-degree coefficient at `t^{m * n + m'}` is nonzero in every
coordinate `i : Fin n` whenever `z` has nonzero coordinates. -/
theorem example_top_coeff_ne_zero {p q : ℂ} {k n m m' : ℕ} {Λ' : Fin n → ℕ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1)
    (hm1 : 1 ≤ m) (hmk : m < k) (hq2 : q ^ 2 = p ^ m) (i : Fin n)
    {z : Fin n → ℂ} (hz : ∀ j, z j ≠ 0) :
    evalLaurentZ hz
      (laurentSectionCoeffPoly p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
        (fun _ : Fin 1 ↦ ((m * n + m' : ℕ) : ℤ)) (finEquivWeightIdxOne n i)) ≠ 0 := by
  rw [laurentSectionCoeffPoly_def]
  exact (example_weightMasterPoly_support_and_top hp hk hqk hm1 hmk hq2 i).2 hz

/-- Vector-valued nonvanishing of the top-degree coefficient `Q_{m * n + m'}(z)` for `0 < n`. -/
theorem example_top_sectionCoeff_ne_zero {p q : ℂ} {k n m m' : ℕ} {Λ' : Fin n → ℕ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1) (hn : 0 < n)
    (hm1 : 1 ≤ m) (hmk : m < k) (hq2 : q ^ 2 = p ^ m) {z : Fin n → ℂ} (hz : ∀ j, z j ≠ 0) :
    laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
      (fun _ : Fin 1 ↦ ((m * n + m' : ℕ) : ℤ)) z ≠ 0 := by
  have hq0 : q ≠ 0 := ne_zero_of_pow_eq_one_local hk hqk
  intro hzero
  have hrepr := congrArg (fun v ↦
    (weightSpaceBasis hq0 (fun j ↦ zpow_ne_zero (1 : ℤ) hq0) 1).repr v
      (finEquivWeightIdxOne n ⟨0, hn⟩)) hzero
  rw [weightSpaceBasis_repr_laurentSectionCoeff hq0 (fun _ : Fin 1 ↦ m') Λ' _ hz, map_zero,
    Finsupp.zero_apply] at hrepr
  exact example_top_coeff_ne_zero hp hk hqk hm1 hmk hq2 ⟨0, hn⟩ hz hrepr

/-- Section 6.2 Example flat-section count (L2116--2117): when `m' < k` and `k ∣ m * n`, the
integers `l : ℤ` with `k * l ∈ [m' + 1, m * n + m']` are precisely `1, ..., (m * n) / k`, giving
exactly `(m * n) / k` flat sections. -/
theorem example_flat_section_count {k m m' n : ℕ} (hk : 0 < k) (hm' : m' < k) (hdvd : k ∣ m * n) :
    (∀ l : ℤ, ((m' : ℤ) + 1 ≤ (k : ℤ) * l ∧ (k : ℤ) * l ≤ ((m * n + m' : ℕ) : ℤ)) ↔
        l ∈ Finset.Icc (1 : ℤ) ((m * n / k : ℕ) : ℤ)) ∧
      (Finset.Icc (1 : ℤ) ((m * n / k : ℕ) : ℤ)).card = m * n / k := by
  obtain ⟨d, hd⟩ := hdvd
  have hdiv : m * n / k = d := by rw [hd, Nat.mul_div_cancel_left d hk]
  refine ⟨fun l ↦ ?_, by rw [Int.card_Icc]; omega⟩
  rw [Finset.mem_Icc, hdiv, hd]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by nlinarith, ?_⟩
    by_contra hgt; push Not at hgt
    have : (k : ℤ) * ((d : ℤ) + 1) ≤ (k : ℤ) * l :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    push_cast at h2; nlinarith
  · rintro ⟨h1, h2⟩
    have hlo : (k : ℤ) * 1 ≤ (k : ℤ) * l := mul_le_mul_of_nonneg_left h1 (by omega)
    have hhi : (k : ℤ) * l ≤ (k : ℤ) * (d : ℤ) := mul_le_mul_of_nonneg_left h2 (by omega)
    push_cast; omega

/-- **Section 6.2 Example combined with Theorem `\ref{thm Lau}` (L2111--2125)**:
for `r = 1`, `Λ_i = 1`, `q^2 = p^m` (`1 ≤ m < k`, i.e., `m ∈ {0, ..., k - 1}, m ≠ 0`),
`κ = p^{m'} q^n` (`m' < k`), `k ∣ m * n`, and `Λ'_j = rootExp p k q`:
1. There are `(m * n) / k` integer indices `l ∈ Finset.Icc 1 (m * n / k)` with
   `k * l ∈ [m' + 1, m * n + m']`.
2. Every `Q_{k * l}(z)` (`l ∈ Finset.Icc 1 (m * n / k)`) is a Laurent-polynomial flat section of
   the qKZ connection and a monodromy eigenvector with eigenvalue `1`.
3. Every `Q_{k * l}(z)` with `l ∉ Finset.Icc 1 (m * n / k)` vanishes identically.
4. For `0 < n` and nonzero `z`, the top coefficient `Q_{m * n + m'}(z)` is nonzero. -/
theorem example_laurent_flat_sections {p q κ : ℂ} {k n m m' : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1) (hn : 0 < n)
    (hm1 : 1 ≤ m) (hmk : m < k) (hm' : m' < k) (hdvd : k ∣ m * n)
    (hq2 : q ^ 2 = p ^ m) (hκ : κ = p ^ m' * q ^ n) :
    let Λ' : Fin n → ℕ := fun _ ↦ rootExp p k q
    (Finset.Icc (1 : ℤ) ((m * n / k : ℕ) : ℤ)).card = m * n / k ∧
    (∀ l ∈ Finset.Icc (1 : ℤ) ((m * n / k : ℕ) : ℤ),
      ∀ (j : Fin n) {z : Fin n → ℂ}, z ∈ qkzDomain q (fun _ ↦ q ^ (1 : ℤ)) p 1 →
        laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
            (fun _ : Fin 1 ↦ (k : ℤ) * l) (mulShift z j p) =
          qkzOp (ne_zero_of_pow_eq_one_local hk hqk)
            (fun _ ↦ zpow_ne_zero (1 : ℤ) (ne_zero_of_pow_eq_one_local hk hqk)) κ p 1 j z
            (laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
              (fun _ : Fin 1 ↦ (k : ℤ) * l) z) ∧
        qkzMonodromyOp (ne_zero_of_pow_eq_one_local hk hqk)
            (fun _ ↦ zpow_ne_zero (1 : ℤ) (ne_zero_of_pow_eq_one_local hk hqk)) κ p k 1 j z
            (laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
              (fun _ : Fin 1 ↦ (k : ℤ) * l) z) =
          laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
            (fun _ : Fin 1 ↦ (k : ℤ) * l) z) ∧
    (∀ l : ℤ, l ∉ Finset.Icc (1 : ℤ) ((m * n / k : ℕ) : ℤ) → ∀ z : Fin n → ℂ,
      laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
        (fun _ : Fin 1 ↦ (k : ℤ) * l) z = 0) ∧
    (∀ {z : Fin n → ℂ}, (∀ j, z j ≠ 0) →
      laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ m') Λ'
        (fun _ : Fin 1 ↦ ((m * n + m' : ℕ) : ℤ)) z ≠ 0) := by
  intro Λ'
  have hκHat : ∀ l : Fin 1,
      p ^ ((fun _ : Fin 1 ↦ m') l) =
        κ * q ^ (4 * (l.1 : ℤ) + 2 - 2 * (1 : ℤ) - ∑ _j : Fin n, (1 : ℤ)) :=
    (example_params hp hk hqk hm1 hmk hq2 hκ).1
  have hΛ' : ∀ i : Fin n, p ^ Λ' i = q ^ ((1 : ℤ) * (1 : ℤ)) := fun _ ↦ by
    simp only [Λ', mul_one, zpow_one]; exact pow_rootExp hp hk hqk
  have hcnt := example_flat_section_count hk hm' hdvd
  refine ⟨hcnt.2, fun l _ j {_} hz ↦ ?_, fun l hl z ↦ ?_, fun {_} hz ↦ ?_⟩
  · exact ⟨laurentSectionCoeff_flat hp hk hqk hκHat hΛ' (fun _ ↦ l) j hz,
      laurentSectionCoeff_monodromy_eigen hp hk hqk hκHat hΛ' (fun _ ↦ l) j hz⟩
  · have hnot : ¬ ((m' : ℤ) + 1 ≤ (k : ℤ) * l ∧ (k : ℤ) * l ≤ ((m * n + m' : ℕ) : ℤ)) :=
      fun h ↦ hl ((hcnt.1 l).mp h)
    refine example_laurentSectionCoeff_eq_zero_of_notMem_Icc hp hk hqk hm1 hmk hq2
      (fun _ ↦ (k : ℤ) * l) (by omega) z
  · exact example_top_sectionCoeff_ne_zero hp hk hqk hn hm1 hmk hq2 hz

/-- Explicit nonvanishing flat section and monodromy eigenvector in Section 6.2 Example when
`m' = 0` (`κ = q^n`): the top section `Q_{m * n}(z)` at `l = (m * n) / k` is simultaneously
nonzero, a flat section of `K_j(z)`, and a monodromy eigenvector of `\tilde K_j(z)` with
eigenvalue `1`. -/
theorem example_top_flat_section_nonzero_of_m'_eq_zero {p q κ : ℂ} {k n m : ℕ}
    (hp : IsPrimitiveRoot p k) (hk : 0 < k) (hqk : q ^ k = 1) (hn : 0 < n)
    (hm1 : 1 ≤ m) (hmk : m < k) (hdvd : k ∣ m * n) (hq2 : q ^ 2 = p ^ m) (hκ : κ = q ^ n) :
    let Λ' : Fin n → ℕ := fun _ ↦ rootExp p k q
    let lTop : ℤ := ((m * n / k : ℕ) : ℤ)
    ∀ {z : Fin n → ℂ}, z ∈ qkzDomain q (fun _ ↦ q ^ (1 : ℤ)) p 1 →
      laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ 0) Λ'
          (fun _ : Fin 1 ↦ (k : ℤ) * lTop) z ≠ 0 ∧
      ∀ j : Fin n,
        laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ 0) Λ'
            (fun _ : Fin 1 ↦ (k : ℤ) * lTop) (mulShift z j p) =
          qkzOp (ne_zero_of_pow_eq_one_local hk hqk)
            (fun _ ↦ zpow_ne_zero (1 : ℤ) (ne_zero_of_pow_eq_one_local hk hqk)) κ p 1 j z
            (laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ 0) Λ'
              (fun _ : Fin 1 ↦ (k : ℤ) * lTop) z) ∧
        qkzMonodromyOp (ne_zero_of_pow_eq_one_local hk hqk)
            (fun _ ↦ zpow_ne_zero (1 : ℤ) (ne_zero_of_pow_eq_one_local hk hqk)) κ p k 1 j z
            (laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ 0) Λ'
              (fun _ : Fin 1 ↦ (k : ℤ) * lTop) z) =
          laurentSectionCoeff p k q (fun _ : Fin n ↦ (1 : ℤ)) (fun _ : Fin 1 ↦ 0) Λ'
            (fun _ : Fin 1 ↦ (k : ℤ) * lTop) z := by
  intro Λ' lTop z hz
  have hκ' : κ = p ^ 0 * q ^ n := by simpa using hκ
  have hall := example_laurent_flat_sections hp hk hqk hn hm1 hmk hk hdvd hq2 hκ'
  have hmul : (k : ℤ) * lTop = ((m * n + 0 : ℕ) : ℤ) := by
    dsimp only [lTop]
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hlTop : lTop ∈ Finset.Icc (1 : ℤ) ((m * n / k : ℕ) : ℤ) := by
    rw [Finset.mem_Icc]
    refine ⟨?_, le_rfl⟩
    have hpos : 0 < m * n := Nat.mul_pos (by omega) hn
    have hdiv_pos : 0 < m * n / k := Nat.div_pos (Nat.le_of_dvd hpos hdvd) hk
    dsimp only [lTop]; omega
  refine ⟨?_, fun j ↦ hall.2.1 lTop hlTop j hz⟩
  simpa only [hmul] using hall.2.2.2 hz.1

end ExampleSection62

end

end Papers.arxiv_2609_17742
