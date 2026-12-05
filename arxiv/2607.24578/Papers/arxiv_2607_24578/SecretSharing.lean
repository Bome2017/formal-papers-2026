module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.ZeroPadding
public import Papers.arxiv_2607_24578.PacketInsertion

/-!
# `(D, D)`-Threshold Dummy-Packet Secret Sharing and Subset Indistinguishability

Formalizes Section III-B (`\label{subsection:dummy_distribution}`) of Mohsen Abedi, Ahmed Badawy,
and Amr Mohamed, *Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`) over
$\mathbb{F}_2 = \mathrm{ZMod}\, 2$ under standard Lean axioms:

* `(D, D)`-threshold dummy-share construction `mkDummyShares`, randomized share law
  `secretSharePMF`, and XOR/linear-inverse combinator `combineShares`, instantiated concretely via
  `Pi.zeroPadLinearMap` for $n \ge N$.
* Exact state recovery from all $D$ shares (`0 < D`), perfect `(D, D)`-threshold secrecy on every
  proper subset `K.card < D`, `n`-bit Shannon entropy of every individual dummy share (`2 ≤ D`),
  and statistical uniformity of `insertedBlockPMF` on every row subset omitting at least one dummy
  slot.

## Main declarations

* `leftInverse_zeroPadLinearMap_zmod_two`, `mkDummyShares`, `secretSharePMF`, `combineShares`,
  `combineShares_mkDummyShares`, `combineShares_of_mem_support_secretSharePMF`,
  `combineShares_mkDummyShares_zeroPad`.
* `map_secretSharePMF_proper_subset`, `map_secretSharePMF_row`,
  `pmfEntropyBase_two_uniformFintype_bitVec`, `pmfEntropyBase_map_secretSharePMF_row`,
  `secretSharePMF_one_eq_pure`.
* `insertedBlockPMF`, `insertedBlockPMF_eq_map_prod`, `insertedBlockParamEquiv`,
  `map_insertedBlockPMF_of_not_subset`, `map_insertedBlockPMF_of_card_lt`.

## Source correspondence

* Section III-A (`\label{eq:secret_sharing}`): `secretSharePMF`, `combineShares`.
* Section III-B (`\label{subsection:dummy_distribution}`, `\label{eq:dummy_generator_entropy_1}`,
  `\label{eq:combinator_entropy_1}`): `leftInverse_zeroPadLinearMap_zmod_two`, `mkDummyShares`,
  `secretSharePMF`, `combineShares`, `combineShares_mkDummyShares`,
  `combineShares_of_mem_support_secretSharePMF`, `combineShares_mkDummyShares_zeroPad`,
  `map_secretSharePMF_proper_subset`, `map_secretSharePMF_row`,
  `pmfEntropyBase_two_uniformFintype_bitVec`, `pmfEntropyBase_map_secretSharePMF_row`,
  `secretSharePMF_one_eq_pure`, `insertedBlockPMF`, `map_insertedBlockPMF_of_not_subset`,
  `map_insertedBlockPMF_of_card_lt`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_24578

open scoped BigOperators ENNReal
open Finset Function InformationTheory Matrix

section Helpers

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact False.elim (hx rfl)
  · rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

private lemma zmod_two_vec_add_self {ι : Type*} (v : ι → ZMod 2) : v + v = 0 :=
  funext fun i ↦ zmod_two_add_self (v i)

private lemma zmod_two_eq_of_add_eq {ι : Type*} {u v w : ι → ZMod 2} (h : u + v = w) :
    u = w + v := by rw [← h, add_assoc, zmod_two_vec_add_self, add_zero]

private lemma sum_fin_erase_last {D : ℕ} {M : Type*} [AddCommMonoid M] (hD : 0 < D)
    (f : Fin D → M) :
    ∑ k ∈ Finset.univ.erase ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩, f k =
      ∑ i : Fin (D - 1), f ⟨i.1, by omega⟩ := by
  let last : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
  refine Finset.sum_bij (fun k hk ↦ ⟨k.1, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    fun k _ ↦ rfl
  · have hne : (k : ℕ) ≠ D - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
    omega
  · intro k₁ _ k₂ _ h
    exact Fin.ext (congrArg (fun x : Fin (D - 1) ↦ (x : ℕ)) h)
  · intro i _
    refine ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Fin.ext rfl⟩
    intro h; have hval : (i : ℕ) = D - 1 := congrArg (fun x : Fin D ↦ (x : ℕ)) h; omega

private lemma pmf_eq_uniformFintype_of_const {H : Type*} [Fintype H] [Nonempty H]
    (p : PMF H) (hconst : ∀ h₁ h₂ : H, p h₁ = p h₂) : p = PMF.uniformFintype H := by
  obtain ⟨h₀⟩ := ‹Nonempty H›
  have hsum : ∑ h : H, p h = 1 := (tsum_fintype fun h ↦ p h).symm.trans p.tsum_coe
  have hcard : (Fintype.card H : ℝ≥0∞) * p h₀ = 1 := by
    have hcongr : ∑ h : H, p h = ∑ _ : H, p h₀ := Finset.sum_congr rfl fun h _ ↦ hconst h h₀
    rwa [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hp₀ : p h₀ = (Fintype.card H : ℝ≥0∞)⁻¹ := by
    have hne0 : (Fintype.card H : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hnetop : (Fintype.card H : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc p h₀ = (Fintype.card H : ℝ≥0∞)⁻¹ * ((Fintype.card H : ℝ≥0∞) * p h₀) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
      _ = (Fintype.card H : ℝ≥0∞)⁻¹ := by rw [hcard, mul_one]
  ext h; rw [hconst h h₀, hp₀, PMF.uniformFintype_apply]

private lemma map_uniformFintype_equiv {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b; rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have hne : b ≠ e a := fun h ↦ ha (by rw [h, e.symm_apply_apply])
    simp [hne]

private lemma uniformFintype_prod_map {α β γ : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (g : β → γ) :
    (PMF.uniformFintype α).prod ((PMF.uniformFintype β).map g) =
      (PMF.uniformFintype (α × β)).map (Prod.map id g) := by
  classical
  have hprod : (PMF.uniformFintype α).prod (PMF.uniformFintype β) =
      PMF.uniformFintype (α × β) := by
    ext ⟨a, b⟩
    rw [PMF.prod_apply, PMF.uniformFintype_apply, PMF.uniformFintype_apply,
      PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (.inl (ENNReal.natCast_ne_top _))]
  rw [← hprod]; ext ⟨a, c⟩
  rw [PMF.prod_apply, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
    Fintype.sum_prod_type, Finset.mul_sum]
  symm
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hb : c = g b <;> simp [Prod.map, hb]
  · intro a' _ ha'
    exact Finset.sum_eq_zero fun b _ ↦ by simp [Prod.map, ha'.symm]
  · intro ha; exact False.elim (ha (Finset.mem_univ a))

private lemma map_uniformFintype_affine_of_surjective
    {G H : Type*} [AddCommGroup G] [Fintype G] [Nonempty G]
    [AddCommGroup H] [Fintype H] [Nonempty H]
    (f : G →+ H) (hf : Function.Surjective f) (c : H) :
    (PMF.uniformFintype G).map (fun g ↦ f g + c) = PMF.uniformFintype H := by
  classical
  refine pmf_eq_uniformFintype_of_const _ fun h₁ h₂ ↦ ?_
  obtain ⟨g₀, hg₀⟩ := hf (h₁ - h₂)
  have hshift : ((PMF.uniformFintype G).map (Equiv.addRight g₀)).map (fun g ↦ f g + c) =
      (PMF.uniformFintype G).map (fun g ↦ f g + c) := by rw [map_uniformFintype_equiv]
  conv_lhs => rw [← hshift, PMF.map_comp]
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun g ↦ ?_
  have heq : (h₁ = f (g + g₀) + c) ↔ (h₂ = f g + c) := by
    rw [map_add, hg₀]
    refine ⟨fun h ↦ sub_eq_zero.mp ?_, fun h ↦ by subst h; abel⟩
    have h0 := sub_eq_zero.mpr h; abel_nf at h0 ⊢; exact h0.symm ▸ by abel
  change (if h₁ = f (g + g₀) + c then PMF.uniformFintype G g else 0) =
    if h₂ = f g + c then PMF.uniformFintype G g else 0
  by_cases h₂eq : h₂ = f g + c
  · have h₁eq : h₁ = f (g + g₀) + c := heq.mpr h₂eq; rw [map_add] at h₁eq; simp [h₁eq, h₂eq]
  · have h₁ne : h₁ ≠ f (g + g₀) + c := mt heq.mp h₂eq; rw [map_add] at h₁ne; simp [h₁ne, h₂eq]

private lemma pmfEntropyBase_uniformFintype {X : Type*} [Fintype X] [Nonempty X] (D : ℕ) :
    pmfEntropyBase D (PMF.uniformFintype X) = Real.log (Fintype.card X) / Real.log D := by
  have hsh : pmfShannonEntropyReal (PMF.uniformFintype X) = Real.log (Fintype.card X) :=
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype X)).mpr rfl
  rw [pmfEntropyBase_def, ← pmfShannonEntropyReal_def, hsh]

end Helpers


/-! ### Section III-B: `(D, D)`-threshold secret sharing and indistinguishability -/

section SecretSharing

/-- `(D, D)`-threshold dummy-share constructor placing `r` in rows `< D - 1` and
`L sNext + ∑ i, r i` in row `D - 1`. -/
def mkDummyShares {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    Matrix (Fin D) (Fin n) (ZMod 2) :=
  Matrix.of fun (k : Fin D) ↦
    if hk : (k : ℕ) < D - 1 then r ⟨k, hk⟩ else L sNext + ∑ i : Fin (D - 1), r i
/-- Definitional expansion of `mkDummyShares`. -/
theorem mkDummyShares_def {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    mkDummyShares L sNext r = Matrix.of fun (k : Fin D) ↦
      if hk : (k : ℕ) < D - 1 then r ⟨k, hk⟩ else L sNext + ∑ i : Fin (D - 1), r i := by rfl

@[simp, grind =]
theorem mkDummyShares_apply_of_lt {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2)
    {k : Fin D} (hk : (k : ℕ) < D - 1) : mkDummyShares L sNext r k = r ⟨k, hk⟩ := by
  ext c; simp [mkDummyShares_def, hk]

@[simp, grind =]
theorem mkDummyShares_last {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (hD : 0 < D) (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    mkDummyShares L sNext r ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩ =
      L sNext + ∑ i : Fin (D - 1), r i := by ext c; simp [mkDummyShares_def]

/-- For `0 < D`, summing all `D` rows of `mkDummyShares L sNext r` recovers `L sNext`. -/
@[simp] theorem sum_mkDummyShares {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (hD : 0 < D) (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    ∑ k : Fin D, mkDummyShares L sNext r k = L sNext := by
  let last : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin D ↦ mkDummyShares L sNext r k)
    (Finset.mem_univ last)
  rw [← hsplit, mkDummyShares_last L hD sNext r,
    sum_fin_erase_last hD (fun k ↦ mkDummyShares L sNext r k)]
  have hcongr : (∑ i : Fin (D - 1), mkDummyShares L sNext r ⟨i.1, by omega⟩) =
      ∑ i : Fin (D - 1), r i :=
    Finset.sum_congr rfl fun i _ ↦ mkDummyShares_apply_of_lt L sNext r i.2
  rw [hcongr, add_assoc, zmod_two_vec_add_self, add_zero]

/-- Distribution of the `D` secret-shared dummy packets for next state `sNext`. -/
noncomputable def secretSharePMF (D : ℕ) {N n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (sNext : Fin N → ZMod 2) :
    PMF (Matrix (Fin D) (Fin n) (ZMod 2)) :=
  (PMF.uniformFintype (Fin (D - 1) → Fin n → ZMod 2)).map (mkDummyShares L sNext)
/-- Definitional expansion of `secretSharePMF`. -/
theorem secretSharePMF_def (D : ℕ) {N n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (sNext : Fin N → ZMod 2) :
    secretSharePMF D L sNext =
      (PMF.uniformFintype (Fin (D - 1) → Fin n → ZMod 2)).map (mkDummyShares L sNext) := by rfl

/-- Combination map $\mathcal{C}(\mathbf{d}) = L^{-1}(\bigoplus_{k=1}^D d_k)$ recovering `sNext`. -/
def combineShares {N D n : ℕ} (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) : Fin N → ZMod 2 := LInv (∑ k : Fin D, d k)
/-- Definitional expansion of `combineShares`. -/
theorem combineShares_def {N D n : ℕ} (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) : combineShares LInv d = LInv (∑ k : Fin D, d k) := by rfl
@[simp, grind =]
theorem combineShares_apply {N D n : ℕ} (LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2))
    (d : Matrix (Fin D) (Fin n) (ZMod 2)) (i : Fin N) :
    combineShares LInv d i = LInv (∑ k : Fin D, d k) i := by rfl

/-- **Condition (i) — Exact combination recovery** for all randomness `r` (`0 < D`). -/
@[simp] theorem combineShares_mkDummyShares {N D n : ℕ}
    {L : (Fin N → ZMod 2) → (Fin n → ZMod 2)} {LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)}
    (hD : 0 < D) (hL : Function.LeftInverse LInv L)
    (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    combineShares LInv (mkDummyShares L sNext r) = sNext := by
  rw [combineShares_def, sum_mkDummyShares L hD sNext r, hL sNext]

/-- **Condition (i) on `secretSharePMF` support**: every `d ∈ (secretSharePMF D L sNext).support`
combines to `sNext` (`0 < D`). -/
theorem combineShares_of_mem_support_secretSharePMF {N D n : ℕ}
    {L : (Fin N → ZMod 2) → (Fin n → ZMod 2)} {LInv : (Fin n → ZMod 2) → (Fin N → ZMod 2)}
    (hD : 0 < D) (hL : Function.LeftInverse LInv L)
    {sNext : Fin N → ZMod 2} {d : Matrix (Fin D) (Fin n) (ZMod 2)}
    (hd : d ∈ (secretSharePMF D L sNext).support) : combineShares LInv d = sNext := by
  rw [secretSharePMF_def, PMF.support_map, PMF.support_uniformFintype, Set.image_univ] at hd
  rcases hd with ⟨r, rfl⟩; exact combineShares_mkDummyShares hD hL sNext r

/-- Canonical left-invertible zero-padding embedding via `Pi.zeroPadLinearMap` for `N ≤ n`. -/
theorem leftInverse_zeroPadLinearMap_zmod_two {N n : ℕ} (hNn : N ≤ n) :
    Function.LeftInverse (Pi.zeroPadLinearMap (ZMod 2) n N)
      (Pi.zeroPadLinearMap (ZMod 2) N n) := Pi.zeroPadLinearMap_zeroPadLinearMap hNn

/-- Explicit recovery specialization of `combineShares` via `Pi.zeroPadLinearMap` (`N ≤ n`). -/
theorem combineShares_mkDummyShares_zeroPad {N D n : ℕ} (hD : 0 < D) (hNn : N ≤ n)
    (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    combineShares (Pi.zeroPadLinearMap (ZMod 2) n N)
      (mkDummyShares (Pi.zeroPadLinearMap (ZMod 2) N n) sNext r) = sNext :=
  combineShares_mkDummyShares hD (leftInverse_zeroPadLinearMap_zmod_two hNn) sNext r

private def mkDummySharesLinear (N D n : ℕ) :
    (Fin (D - 1) → Fin n → ZMod 2) →+ Matrix (Fin D) (Fin n) (ZMod 2) where
  toFun r := mkDummyShares (0 : (Fin N → ZMod 2) → (Fin n → ZMod 2)) 0 r
  map_zero' := by ext k c; by_cases hk : (k : ℕ) < D - 1 <;> simp [mkDummyShares_def, hk]
  map_add' r₁ r₂ := by
    ext k c; by_cases hk : (k : ℕ) < D - 1 <;> simp [mkDummyShares_def, hk, Finset.sum_add_distrib]

private lemma mkDummyShares_affine_decomp {N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (sNext : Fin N → ZMod 2) (r : Fin (D - 1) → Fin n → ZMod 2) :
    mkDummyShares L sNext r = mkDummySharesLinear N D n r + mkDummyShares L sNext 0 := by
  ext k c
  change mkDummyShares L sNext r k c =
    mkDummyShares (0 : (Fin N → ZMod 2) → (Fin n → ZMod 2)) 0 r k c + mkDummyShares L sNext 0 k c
  by_cases hk : (k : ℕ) < D - 1 <;> simp [mkDummyShares_def, hk, add_comm]

/-- **Condition (ii) — Perfect `(D, D)`-threshold secrecy**: for every proper subset
`K : Finset (Fin D)` (`K.card < D`), the joint marginal on `K` under `secretSharePMF D L sNext`
equals `PMF.uniformFintype (K → Fin n → ZMod 2)` (independent of `sNext`). -/
theorem map_secretSharePMF_proper_subset {N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (sNext : Fin N → ZMod 2) {K : Finset (Fin D)} (hK : K.card < D) :
    (secretSharePMF D L sNext).map (fun d (k : K) ↦ d k.1) =
      PMF.uniformFintype (K → Fin n → ZMod 2) := by
  classical
  have hD : 0 < D := Nat.zero_lt_of_lt hK
  have hnot_univ : K ≠ Finset.univ := fun hu ↦ by simp [hu] at hK
  obtain ⟨k₀, -, hk₀K⟩ : ∃ k₀ ∈ (Finset.univ : Finset (Fin D)), k₀ ∉ K := by
    by_contra! hsub
    exact hnot_univ (Finset.eq_univ_iff_forall.mpr fun k ↦ hsub k (Finset.mem_univ k))
  let resK : Matrix (Fin D) (Fin n) (ZMod 2) →+ (K → Fin n → ZMod 2) :=
    { toFun := fun d k ↦ d k.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let f : (Fin (D - 1) → Fin n → ZMod 2) →+ (K → Fin n → ZMod 2) :=
    resK.comp (mkDummySharesLinear N D n)
  have hsurj : Function.Surjective f := fun y ↦ by
    let last : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
    by_cases hlast : last ∈ K
    · have hk₀_lt : (k₀ : ℕ) < D - 1 := by
        have hne : (k₀ : ℕ) ≠ D - 1 := fun h ↦ hk₀K (by rwa [show k₀ = last from Fin.ext h])
        omega
      let i₀ : Fin (D - 1) := ⟨k₀.1, hk₀_lt⟩
      let rBase : Fin (D - 1) → Fin n → ZMod 2 := fun i ↦
        if hiK : (⟨i.1, by omega⟩ : Fin D) ∈ K then y ⟨⟨i.1, by omega⟩, hiK⟩ else 0
      let v₀ : Fin n → ZMod 2 := y ⟨last, hlast⟩ + ∑ i ∈ Finset.univ.erase i₀, rBase i
      refine ⟨Function.update rBase i₀ v₀, ?_⟩
      ext ⟨k, hkK⟩ c
      change mkDummyShares (0 : (Fin N → ZMod 2) → (Fin n → ZMod 2)) 0
        (Function.update rBase i₀ v₀) k c = y ⟨k, hkK⟩ c
      by_cases hk_lt : (k : ℕ) < D - 1
      · have hne_i₀ : (⟨k.1, hk_lt⟩ : Fin (D - 1)) ≠ i₀ := fun h ↦ hk₀K (by
          have hval : (k : ℕ) = k₀.1 := congrArg (fun x : Fin (D - 1) ↦ (x : ℕ)) h
          rwa [← Fin.ext hval])
        rw [mkDummyShares_apply_of_lt _ _ _ hk_lt, Function.update_of_ne hne_i₀]; simp [rBase, hkK]
      · have hk_ltD : (k : ℕ) < D := k.isLt
        have hk_eq : k = last := Fin.ext (by dsimp [last]; omega)
        subst hk_eq; rw [mkDummyShares_last _ hD]
        have hsum_r : ∑ i : Fin (D - 1), Function.update rBase i₀ v₀ i = y ⟨last, hlast⟩ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
          have herase : ∑ i ∈ Finset.univ.erase i₀, Function.update rBase i₀ v₀ i =
              ∑ i ∈ Finset.univ.erase i₀, rBase i :=
            Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _
          dsimp [v₀]; rw [herase, add_assoc, zmod_two_vec_add_self, add_zero]
        simp [hsum_r]
    · refine ⟨fun i ↦ if hiK : (⟨i.1, by omega⟩ : Fin D) ∈ K then
          y ⟨⟨i.1, by omega⟩, hiK⟩ else 0, ?_⟩
      ext ⟨k, hkK⟩ c; have hk_ltD : (k : ℕ) < D := k.isLt
      have hk_lt : (k : ℕ) < D - 1 := by
        have hne : (k : ℕ) ≠ D - 1 := fun h ↦ hlast (by rwa [← show k = last from Fin.ext h])
        omega
      change mkDummyShares (0 : (Fin N → ZMod 2) → (Fin n → ZMod 2)) 0 _ k c = y ⟨k, hkK⟩ c
      rw [mkDummyShares_apply_of_lt _ _ _ hk_lt]; simp [hkK]
  rw [secretSharePMF_def, PMF.map_comp]
  have hcomp : ((fun d (k : K) ↦ d k.1) ∘ mkDummyShares L sNext) =
      fun r ↦ f r + resK (mkDummyShares L sNext 0) := by
    ext r k c; change mkDummyShares L sNext r k.1 c = _; rw [mkDummyShares_affine_decomp]; rfl
  rw [hcomp]; exact map_uniformFintype_affine_of_surjective f hsurj (resK (mkDummyShares L sNext 0))

/-- Base-`2` Shannon entropy of `PMF.uniformFintype (Fin n → ZMod 2)` equals `n` bits. -/
@[simp] theorem pmfEntropyBase_two_uniformFintype_bitVec (n : ℕ) :
    pmfEntropyBase 2 (PMF.uniformFintype (Fin n → ZMod 2)) = (n : ℝ) := by
  rw [pmfEntropyBase_uniformFintype 2, Fintype.card_fun, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

/-- **Condition (iii) — Single-share uniformity** (`2 ≤ D`). -/
theorem map_secretSharePMF_row {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (hD : 2 ≤ D) (sNext : Fin N → ZMod 2) (k : Fin D) :
    (secretSharePMF D L sNext).map (fun d ↦ d k) = PMF.uniformFintype (Fin n → ZMod 2) := by
  let K : Finset (Fin D) := {k}
  have hK : K.card < D := by simp [K]; omega
  let ev : (K → Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    { toFun := fun f ↦ f ⟨k, Finset.mem_singleton_self k⟩, invFun := fun v _ ↦ v
      left_inv := fun f ↦ by ext ⟨j, hj⟩; cases Finset.mem_singleton.mp hj; rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : (fun d : Matrix (Fin D) (Fin n) (ZMod 2) ↦ d k) = ev ∘ fun d (j : K) ↦ d j.1 :=
    rfl
  rw [hcomp, ← PMF.map_comp, map_secretSharePMF_proper_subset L sNext hK,
    map_uniformFintype_equiv ev]

/-- **Condition (iii) — Exact `n`-bit Shannon entropy of every dummy packet** (`2 ≤ D`). -/
theorem pmfEntropyBase_map_secretSharePMF_row {N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (hD : 2 ≤ D) (sNext : Fin N → ZMod 2) (k : Fin D) :
    pmfEntropyBase 2 ((secretSharePMF D L sNext).map (fun d ↦ d k)) = (n : ℝ) := by
  rw [map_secretSharePMF_row L hD sNext k, pmfEntropyBase_two_uniformFintype_bitVec]

/-- Sharpness of `2 ≤ D`: at `D = 1`, `secretSharePMF 1 L sNext` is `PMF.pure` at `L sNext`. -/
theorem secretSharePMF_one_eq_pure {N n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2)) (sNext : Fin N → ZMod 2) :
    secretSharePMF 1 L sNext = PMF.pure (Matrix.of fun (_ : Fin 1) ↦ L sNext) := by
  have hconst : mkDummyShares (D := 1) L sNext =
      Function.const (Fin (1 - 1) → Fin n → ZMod 2) (Matrix.of fun (_ : Fin 1) ↦ L sNext) := by
    ext r k c; fin_cases k; simp [mkDummyShares_def]
  rw [secretSharePMF_def, hconst, PMF.map_const]

/-- Distribution of the `N × n` inserted block `insertDummy x d s hs` formed from independent
uniform `x` and `d ~ secretSharePMF D L sNext`. -/
noncomputable def insertedBlockPMF {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D)
    (sNext : Fin N → ZMod 2) : PMF (Matrix (Fin N) (Fin n) (ZMod 2)) :=
  ((PMF.uniformFintype (Matrix (Fin (N - D)) (Fin n) (ZMod 2))).prod
    (secretSharePMF D L sNext)).map fun xd ↦ insertDummy xd.1 xd.2 s hs
/-- Definitional expansion of `insertedBlockPMF`. -/
theorem insertedBlockPMF_def {N D n : ℕ} (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) (sNext : Fin N → ZMod 2) :
    insertedBlockPMF L s hs sNext =
      ((PMF.uniformFintype (Matrix (Fin (N - D)) (Fin n) (ZMod 2))).prod
        (secretSharePMF D L sNext)).map fun xd ↦ insertDummy xd.1 xd.2 s hs := by rfl

/-- Product-parameterization form of `insertedBlockPMF` over uniform data and share randomness. -/
theorem insertedBlockPMF_eq_map_prod {N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) (sNext : Fin N → ZMod 2) :
    insertedBlockPMF L s hs sNext =
      (PMF.uniformFintype
        (Matrix (Fin (N - D)) (Fin n) (ZMod 2) × (Fin (D - 1) → Fin n → ZMod 2))).map
        (fun xr ↦ insertDummy xr.1 (mkDummyShares L sNext xr.2) s hs) := by
  rw [insertedBlockPMF_def, secretSharePMF_def, uniformFintype_prod_map, PMF.map_comp]; rfl

/-- Bijection between `(x, r)` randomness and blocks `P` satisfying `s ᵥ* P = L sNext`. -/
noncomputable def insertedBlockParamEquiv {N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) (hD : 0 < D) (sNext : Fin N → ZMod 2) :
    (Matrix (Fin (N - D)) (Fin n) (ZMod 2) × (Fin (D - 1) → Fin n → ZMod 2)) ≃
      {P : Matrix (Fin N) (Fin n) (ZMod 2) // s ᵥ* P = L sNext} where
  toFun xr := ⟨insertDummy xr.1 (mkDummyShares L sNext xr.2) s hs, by
    rw [vecMul_insertDummy, sum_mkDummyShares L hD sNext xr.2]⟩
  invFun P := (extractData P.1 s hs, fun i ↦ extractDummy P.1 s hs ⟨i.1, by omega⟩)
  left_inv xr := Prod.ext (extractData_insertDummy _ _ s hs) <| by
    ext i c
    change extractDummy (insertDummy xr.1 (mkDummyShares L sNext xr.2) s hs) s hs ⟨i.1, _⟩ c =
      xr.2 i c
    rw [extractDummy_insertDummy, mkDummyShares_apply_of_lt L sNext xr.2 i.2]
  right_inv P := Subtype.ext <| by
    have hsum : ∑ k : Fin D, extractDummy P.1 s hs k = L sNext := by
      rw [← vecMul_eq_sum_extractDummy P.1 s hs, P.2]
    let r : Fin (D - 1) → Fin n → ZMod 2 := fun i ↦ extractDummy P.1 s hs ⟨i.1, by omega⟩
    let last : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin D ↦ extractDummy P.1 s hs k)
      (Finset.mem_univ last)
    rw [← hsplit, sum_fin_erase_last hD (fun k ↦ extractDummy P.1 s hs k)] at hsum
    have hlast : extractDummy P.1 s hs last = L sNext + ∑ i : Fin (D - 1), r i :=
      zmod_two_eq_of_add_eq hsum
    have hd : mkDummyShares L sNext r = extractDummy P.1 s hs := by
      ext k c; by_cases hk : (k : ℕ) < D - 1
      · rw [mkDummyShares_apply_of_lt _ _ _ hk]
      · have hk_ltD : (k : ℕ) < D := k.isLt
        have hk_eq : k = last := Fin.ext (by dsimp [last]; omega)
        subst hk_eq; rw [mkDummyShares_last _ hD, hlast]
    change insertDummy (extractData P.1 s hs) (mkDummyShares L sNext r) s hs = P.1
    rw [hd, insertDummy_extractData_extractDummy]

@[simp, grind =]
theorem coe_insertedBlockParamEquiv_apply {N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2))
    (s : Fin N → ZMod 2) (hs : hammingNorm s = D) (hD : 0 < D) (sNext : Fin N → ZMod 2)
    (xr : Matrix (Fin (N - D)) (Fin n) (ZMod 2) × (Fin (D - 1) → Fin n → ZMod 2)) :
    ((insertedBlockParamEquiv L s hs hD sNext xr) : Matrix (Fin N) (Fin n) (ZMod 2)) =
      insertDummy xr.1 (mkDummyShares L sNext xr.2) s hs := by
  rfl

/-- **Condition (iii) — Inserted-block subset indistinguishability**: for every subset
`I : Finset (Fin N)` not containing all dummy slots of `s`, the rows indexed by `I` in
`insertedBlockPMF L s hs sNext` follow `PMF.uniformFintype (I → Fin n → ZMod 2)`. -/
theorem map_insertedBlockPMF_of_not_subset {N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2)) {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    (sNext : Fin N → ZMod 2) {I : Finset (Fin N)}
    (hI : ¬ (Finset.univ.filter fun j : Fin N ↦ s j ≠ 0) ⊆ I) :
    (insertedBlockPMF L s hs sNext).map (fun P (j : I) ↦ P j.1) =
      PMF.uniformFintype (I → Fin n → ZMod 2) := by
  classical
  obtain ⟨j₀, hj₀_mem, hj₀_notI⟩ := Finset.not_subset.mp hI
  have hj₀_ne : s j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
  have hD : 0 < D := hs ▸ Finset.card_pos.mpr ⟨j₀, hj₀_mem⟩
  let Φ₀ : (Matrix (Fin (N - D)) (Fin n) (ZMod 2) × (Fin (D - 1) → Fin n → ZMod 2)) →+
      Matrix (Fin N) (Fin n) (ZMod 2) :=
    { toFun := fun xr ↦ insertDummy xr.1 (mkDummySharesLinear N D n xr.2) s hs
      map_zero' := by
        change insertDummy 0 (mkDummySharesLinear N D n 0) s hs = 0; rw [map_zero, insertDummy_zero]
      map_add' := fun xr₁ xr₂ ↦ by
        change insertDummy (xr₁.1 + xr₂.1) (mkDummySharesLinear N D n (xr₁.2 + xr₂.2)) s hs =
          insertDummy xr₁.1 (mkDummySharesLinear N D n xr₁.2) s hs +
            insertDummy xr₂.1 (mkDummySharesLinear N D n xr₂.2) s hs
        rw [map_add, insertDummy_add] }
  let resI : Matrix (Fin N) (Fin n) (ZMod 2) →+ (I → Fin n → ZMod 2) :=
    { toFun := fun P j ↦ P j.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective (resI.comp Φ₀) := fun Y ↦ by
    let P₀ : Matrix (Fin N) (Fin n) (ZMod 2) := Matrix.of fun (j : Fin N) ↦
      if hj : j ∈ I then Y ⟨j, hj⟩ else if j = j₀ then ∑ i : I, s i.1 • Y i else 0
    have hsP₀ : s ᵥ* P₀ = 0 := by
      ext c; change (∑ j : Fin N, s j * P₀ j c) = 0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have hj₀_val : s j₀ * P₀ j₀ c = ∑ i : I, s i.1 * Y i c := by
        rw [zmod_two_eq_one_of_ne_zero hj₀_ne, one_mul]; simp [P₀, hj₀_notI, Finset.sum_apply]
      have hsubI : I ⊆ Finset.univ.erase j₀ := fun j hj ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hj₀_notI (heq ▸ hj), Finset.mem_univ j⟩
      have herase : ∑ j ∈ Finset.univ.erase j₀, s j * P₀ j c = ∑ j ∈ I, s j * P₀ j c :=
        (Finset.sum_subset hsubI fun j hj hjI ↦ by
          simp [P₀, hjI, (Finset.mem_erase.mp hj).1]).symm
      have hsumI : ∑ j ∈ I, s j * P₀ j c = ∑ i : I, s i.1 * Y i c := by
        rw [← Finset.sum_coe_sort I]; exact Finset.sum_congr rfl fun i _ ↦ by simp [P₀, i.2]
      rw [hj₀_val, herase, hsumI, zmod_two_add_self]
    let e₀ := insertedBlockParamEquiv (0 : (Fin N → ZMod 2) → (Fin n → ZMod 2)) s hs hD 0
    refine ⟨e₀.symm ⟨P₀, hsP₀⟩, ?_⟩
    have hΦ : Φ₀ (e₀.symm ⟨P₀, hsP₀⟩) = P₀ :=
      congrArg Subtype.val (e₀.apply_symm_apply ⟨P₀, hsP₀⟩)
    change resI (Φ₀ (e₀.symm ⟨P₀, hsP₀⟩)) = Y
    rw [hΦ]; ext ⟨j, hj⟩ c; change P₀ j c = Y ⟨j, hj⟩ c; simp [P₀, hj]
  let cBlock : Matrix (Fin N) (Fin n) (ZMod 2) := insertDummy 0 (mkDummyShares L sNext 0) s hs
  rw [insertedBlockPMF_eq_map_prod, PMF.map_comp]
  have hcomp : ((fun P (j : I) ↦ P j.1) ∘ fun xr :
        Matrix (Fin (N - D)) (Fin n) (ZMod 2) × (Fin (D - 1) → Fin n → ZMod 2) ↦
        insertDummy xr.1 (mkDummyShares L sNext xr.2) s hs) =
      fun xr ↦ (resI.comp Φ₀) xr + resI cBlock := by
    ext xr j c
    have hsplit : insertDummy xr.1 (mkDummyShares L sNext xr.2) s hs = Φ₀ xr + cBlock := by
      rw [mkDummyShares_affine_decomp]
      simpa [Φ₀, cBlock] using
        insertDummy_add xr.1 0 (mkDummySharesLinear N D n xr.2) (mkDummyShares L sNext 0) s hs
    change insertDummy xr.1 (mkDummyShares L sNext xr.2) s hs j.1 c = _; rw [hsplit]; rfl
  rw [hcomp]
  exact map_uniformFintype_affine_of_surjective (resI.comp Φ₀) hsurj (resI cBlock)

/-- Any subset of fewer than `D` block rows (`I.card < D`) in `insertedBlockPMF L s hs sNext` is
uniformly distributed on `I → Fin n → ZMod 2`. -/
theorem map_insertedBlockPMF_of_card_lt {N D n : ℕ}
    (L : (Fin N → ZMod 2) → (Fin n → ZMod 2)) {s : Fin N → ZMod 2} (hs : hammingNorm s = D)
    (sNext : Fin N → ZMod 2) {I : Finset (Fin N)} (hI : I.card < D) :
    (insertedBlockPMF L s hs sNext).map (fun P (j : I) ↦ P j.1) =
      PMF.uniformFintype (I → Fin n → ZMod 2) :=
  map_insertedBlockPMF_of_not_subset L hs sNext fun hsub ↦ by
    have hcard : D ≤ I.card := hs ▸ Finset.card_le_card hsub; omega

end SecretSharing


end Papers.arxiv_2607_24578
