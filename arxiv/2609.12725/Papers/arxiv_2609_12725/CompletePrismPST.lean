module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarojini Mohapatra, Hiranmoy Pal,
   "Fractional revival in complementary prisms of graphs", arXiv:2609.12725,
   https://arxiv.org/abs/2609.12725v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12725.PrismRevival
public import Papers.arxiv_2609_12725.Periodicity

import Mathlib.NumberTheory.Real.Irrational

/-!
# Pair Perfect State Transfer in Complementary Prisms of Complete Graphs

Formalization of Section 4.1 of Mohapatra and Pal (*Fractional revival in complementary prisms
of graphs*, `arXiv:2609.12725v1`): complete characterization of perfect pair state transfer in the
complementary prism `K_n \overline{K_n}` relative to the adjacency, Laplacian, and signless
Laplacian matrices.

## Main declarations

- `complete_complementaryPrism_not_hasPairPST_adj`: Theorem `\label{6t9}` (`A(K_n \overline{K_n})`
  has no pair PST for `n ≥ 2`).
- `pathGraph_four_pairPST_lap`: Laplacian pair PST on `P_4` at `π / √2` between `pairState 0 1`
  and `pairState 2 3`.
- `complete_complementaryPrism_hasPairPST_lap_iff`: Theorem `\label{6th10}`
  (`L(K_n \overline{K_n})` has pair PST iff `n = 2`).
- `top_fin_two_complementaryPrism_pairPSTAt_signless`, `pathGraph_four_pairPST_signless`:
  signless Laplacian pair PST at `π / 2` in `K_2 \overline{K_2}` and `P_4`.
- `complete_complementaryPrism_hasPairPST_signless_iff`: Theorem (L660)
  (`Q(K_n \overline{K_n})` has pair PST iff `n = 2`).

## Source correspondence

Corresponds to Section 4.1 (lines 625–662) of `ComplementaryPrism2026.tex` (`arXiv:2609.12725v1`):
- Theorem `\label{6t9}` (L638–644): `complete_complementaryPrism_not_hasPairPST_adj`.
- Theorem `\label{6th10}` (L647–655): `pathGraph_four_pairPST_lap`,
  `complete_complementaryPrism_hasPairPST_lap_iff`.
- Theorem (L660–662) & L657: `top_fin_two_complementaryPrism_pairPSTAt_signless`,
  `pathGraph_four_pairPST_signless`, `complete_complementaryPrism_hasPairPST_signless_iff`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_12725

/-! ### 1. Irrationality, Low-Cardinality, and Complete-Graph Spectral Helpers -/

section Helpers

private lemma not_isSquare_five : ∀ m : ℕ, m ^ 2 ≠ 5 := by
  intro m hm
  rcases le_or_gt m 2 with hle | hgt
  · interval_cases m <;> norm_num at hm
  · nlinarith

private lemma not_isSquare_add_four_of_pos {m : ℕ} (hm : 1 ≤ m) :
    ∀ t : ℕ, t ^ 2 ≠ m ^ 2 + 4 := by
  intro t ht
  by_cases hm1 : m = 1
  · subst hm1; exact not_isSquare_five t (by simpa using ht)
  · by_cases hm2 : m = 2
    · subst hm2
      rcases le_or_gt t 2 with hle | hgt
      · interval_cases t <;> norm_num at ht
      · nlinarith
    · have hm3 : 3 ≤ m := by omega
      rcases le_or_gt t m with hle | hgt <;> nlinarith

private lemma sqrt_nat_ne_rat {k : ℕ} (hk : ∀ m : ℕ, m ^ 2 ≠ k) (q : ℚ) :
    Real.sqrt (k : ℝ) ≠ (q : ℝ) := by
  have hirr : Irrational (Real.sqrt (k : ℝ)) :=
    irrational_sqrt_natCast_iff.mpr fun ⟨m, hm⟩ ↦ hk m (by rw [sq, hm])
  exact hirr.ne_rat q

private lemma not_hasPairPST_of_card_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind)
    (hcard : Fintype.card V ≤ 2) : ¬ HasPairPST G kind := by
  intro hpst
  obtain ⟨a, b, c, d, hab, hcd, hreal⟩ := (hasPairPST_def G kind).mp hpst
  obtain ⟨τ, hτ⟩ := (hasRealPST_def _ _ _).mp hreal
  obtain ⟨hu, hv, hli, _, _, _, _⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ
  have hne_pm := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  have hnot : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := fun h ↦ by
    rcases (pairState_eq_pm_pairState_iff hab).mpr h with heq | heq
    · exact hne_pm.1 heq
    · exact hne_pm.2 heq
  have huniv : ({a, b} : Finset V) = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hle : ({a, b} : Finset V).card ≤ Finset.univ.card := Finset.card_le_univ _
    rw [Finset.card_pair hab] at hle ⊢
    rw [Finset.card_univ] at hle
    omega
  have hc : c = a ∨ c = b := by
    have hmem : c ∈ ({a, b} : Finset V) := by rw [huniv]; exact Finset.mem_univ c
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  have hd : d = a ∨ d = b := by
    have hmem : d ∈ ({a, b} : Finset V) := by rw [huniv]; exact Finset.mem_univ d
    simpa [Finset.mem_insert, Finset.mem_singleton] using hmem
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · exact hcd rfl
  · exact hnot (Or.inl ⟨rfl, rfl⟩)
  · exact hnot (Or.inr ⟨rfl, rfl⟩)
  · exact hcd rfl

private lemma pairState_swap {V : Type*} [DecidableEq V] (a b : V) :
    pairState b a = -pairState a b := by
  ext v; simp [pairState_apply]; ring

private lemma hasRealPST_pairState_swap_left {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {a b : V} {v : V → ℝ}
    (h : HasRealPST M (pairState a b) v) : HasRealPST M (pairState b a) v := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def _ _ _).mp h
  obtain ⟨hu, hv, hli, hpos, γ, hγ, hwalk⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ
  have hne := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  have hu' : IsRealPureState (pairState b a) := by
    rw [isRealPureState_def, pairState_swap a b, neg_dotProduct, dotProduct_neg, neg_neg]
    exact (isRealPureState_def _).mp hu
  have hli' : LinearIndependent ℝ ![pairState b a, v] :=
    (linearIndependent_pair_iff_ne_pm hu' hv).mpr
      ⟨fun h0 ↦ hne.2 (by rw [pairState_swap a b] at h0; exact neg_eq_iff_eq_neg.mp h0),
       fun h0 ↦ hne.1 (by rw [pairState_swap a b] at h0; exact neg_inj.mp h0)⟩
  refine (hasRealPST_def _ _ _).mpr ⟨τ, (hasRealPSTAt_def _ _ _ τ).mpr
    ⟨hu', hv, hli', hpos, -γ, by simpa using hγ, ?_⟩⟩
  have hcomp : Complex.ofReal ∘ pairState b a = -(Complex.ofReal ∘ pairState a b) := by
    ext x; rw [Function.comp_apply, pairState_swap a b, Pi.neg_apply, Complex.ofReal_neg]; rfl
  rw [hcomp, Matrix.mulVec_neg, hwalk, neg_smul]

private lemma mem_spectrumFinset_of_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {v : V → ℝ} {θ : ℝ}
    (hv0 : v ≠ 0) (hv : M *ᵥ v = θ • v) : θ ∈ hM.spectrumFinset := by
  by_contra hθ
  apply hv0
  have hs := sum_eigenProjection_ofLp hM v
  rw [Finset.sum_eq_zero fun μ hμ ↦ ?_] at hs
  · exact hs.symm
  · have hne : μ ≠ θ := fun heq ↦ hθ (heq ▸ hμ)
    rw [eigenProjection_of_eigenvector hM hv μ, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

private lemma top_isRegularOfDegree {n : ℕ} :
    (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hnbr : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  rw [hnbr, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private lemma pairState_top_adj_mulVec {n : ℕ} (a b : Fin n) :
    (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ *ᵥ pairState a b = (-1 : ℝ) • pairState a b := by
  ext v
  have hsum : ∑ w : Fin n, pairState a b w = 0 := by
    simpa [dotProduct] using pairState_dotProduct_ones a b
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  have hnbr : (⊤ : SimpleGraph (Fin n)).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  rw [hnbr, Finset.sum_erase_eq_sub (Finset.mem_univ v), hsum]
  ring

private lemma pairState_top_lap_mulVec {n : ℕ} (a b : Fin n) :
    (⊤ : SimpleGraph (Fin n)).lapMatrix ℝ *ᵥ pairState a b = (n : ℝ) • pairState a b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun v ↦ Fin.elim0 v
  · have hdeg := top_isRegularOfDegree (n := n)
    have hadj := pairState_top_adj_mulVec a b
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    ext v
    rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply, SimpleGraph.degMatrix,
      Matrix.mulVec_diagonal, hdeg v, hadj, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hn1]
    ring

private lemma pairState_top_signless_mulVec {n : ℕ} (a b : Fin n) :
    (⊤ : SimpleGraph (Fin n)).signlessLapMatrix ℝ *ᵥ pairState a b =
      ((n : ℝ) - 2) • pairState a b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact funext fun v ↦ Fin.elim0 v
  · have hdeg := top_isRegularOfDegree (n := n)
    have hadj := pairState_top_adj_mulVec a b
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    ext v
    rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_mulVec, Pi.add_apply, SimpleGraph.degMatrix,
      Matrix.mulVec_diagonal, hdeg v, hadj, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, hn1]
    ring

private lemma exists_fin_ne {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : ∃ d : Fin n, d ≠ a :=
  Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) a

private lemma mem_activeEigenvalues_pairState_inl_inr {n : ℕ} (kind : GraphMatrixKind)
    {a d : Fin n} (had : a ≠ d) (b' : Fin n) {θ c : ℝ} (hc_irr : ∀ q : ℚ, c ≠ (q : ℝ))
    (heig : graphMatrix (⊤ : SimpleGraph (Fin n)).complementaryPrism kind *ᵥ
        Sum.elim (pairState a d) (c • pairState a d) =
      θ • Sum.elim (pairState a d) (c • pairState a d)) :
    θ ∈ (graphMatrix_isHermitian (⊤ : SimpleGraph (Fin n)).complementaryPrism
      kind).activeEigenvalues (WithLp.toLp 2 (pairState (.inl a) (.inr b'))) := by
  refine (mem_activeEigenvalues_iff_exists_eigenvector _ _ θ).mpr
    ⟨Sum.elim (pairState a d) (c • pairState a d), heig, ?_⟩
  rw [pairState_dotProduct]
  have hs0 : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  let s : ℤ := (if b' = a then 1 else 0) - (if b' = d then 1 else 0)
  have hval : Sum.elim (pairState a d) (c • pairState a d) (.inl a) -
      Sum.elim (pairState a d) (c • pairState a d) (.inr b') =
      (1 / Real.sqrt 2) * (1 - (s : ℝ) * c) := by
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, pairState_apply,
      ↓reduceIte, had, sub_zero, s]
    push_cast; ring
  rw [hval]
  refine mul_ne_zero hs0 (mul_ne_zero hs0 fun h0 ↦ ?_)
  have hs0' : s ≠ 0 := fun hs ↦ by simp [hs] at h0
  exact hc_irr ((1 : ℚ) / (s : ℚ)) (by
    have hsR : (s : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hs0'
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_intCast]
    field_simp [hsR]; linarith)

private lemma not_isPeriodicReal_of_alpha_beta {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {u : V → ℝ} (hu : u ≠ 0)
    {αPos αNeg βPos βNeg : ℝ} (hα_lt : αNeg < αPos)
    (hαPos : αPos ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hαNeg : αNeg ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hβPos : βPos ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    (hβNeg : βNeg ∈ hM.activeEigenvalues (WithLp.toLp 2 u))
    {k : ℕ} (hk : ∀ m : ℕ, m ^ 2 ≠ k) (hdiff : αPos - αNeg = Real.sqrt (k : ℝ))
    {m : ℤ} (hm : m ≠ 0) (hsum : (βPos - αPos) + (βNeg - αNeg) = (m : ℝ)) :
    ¬ IsPeriodicReal M u := by
  intro hper
  have hratio := (ratioCondition_def _).mp ((isPeriodicReal_iff_ratio_condition hM hu).mp hper)
  obtain ⟨q₁, hq₁⟩ := hratio βPos hβPos αPos hαPos αPos hαPos αNeg hαNeg hα_lt.ne'
  obtain ⟨q₂, hq₂⟩ := hratio βNeg hβNeg αNeg hαNeg αPos hαPos αNeg hαNeg hα_lt.ne'
  have hk_ne : Real.sqrt (k : ℝ) ≠ 0 := by
    have hk0 : k ≠ 0 := fun h0 ↦ hk 0 (by simp [h0])
    exact Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0))
  have hadd : (m : ℝ) / Real.sqrt (k : ℝ) = ((q₁ + q₂ : ℚ) : ℝ) := by
    rw [← hsum, ← hdiff, add_div, hq₁, hq₂]; push_cast; ring
  have hq0 : q₁ + q₂ ≠ 0 := fun hq ↦ by
    rw [hq, Rat.cast_zero, div_eq_zero_iff] at hadd
    rcases hadd with hm0 | hsqrt0
    · exact hm (Int.cast_eq_zero.mp hm0)
    · exact hk_ne hsqrt0
  have hmul : (m : ℝ) = ((q₁ + q₂ : ℚ) : ℝ) * Real.sqrt (k : ℝ) := (div_eq_iff hk_ne).mp hadd
  exact sqrt_nat_ne_rat hk ((m : ℚ) / (q₁ + q₂)) (by
    have hqR : ((q₁ + q₂ : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hq0
    rw [Rat.cast_div, Rat.cast_intCast]
    field_simp [hqR]; linarith)

private def pairSign {n : ℕ} (a b p : Fin n) : ℤ :=
  (if p = a then 1 else 0) - (if p = b then 1 else 0)

private def prismPairTag {n : ℕ} (a b : Fin n) : Fin n ⊕ Fin n → ℤ × ℤ
  | .inl p => (pairSign a b p, 0)
  | .inr p => (0, pairSign a b p)

private lemma prism_pair_coord_helpers {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : ℝ) :
    (∀ x, Real.sqrt 2 * Sum.elim (pairState a b) (c • pairState a b) x =
        ((prismPairTag a b x).1 : ℝ) + ((prismPairTag a b x).2 : ℝ) * c) ∧
      (∀ x, -1 ≤ (prismPairTag a b x).1 ∧ (prismPairTag a b x).1 ≤ 1 ∧
        -1 ≤ (prismPairTag a b x).2 ∧ (prismPairTag a b x).2 ≤ 1) ∧
      (∀ x, (prismPairTag a b x).1 = 1 ↔ x = .inl a) ∧
      (∀ x, (prismPairTag a b x).1 = -1 ↔ x = .inl b) ∧
      (∀ x, (prismPairTag a b x).2 = 1 ↔ x = .inr a) ∧
      (∀ x, (prismPairTag a b x).2 = -1 ↔ x = .inr b) := by
  have hs_ne : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rcases x with p | p
    · simp only [Sum.elim_inl, prismPairTag, pairSign, pairState_apply]
      field_simp [hs_ne]; push_cast; ring
    · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul, prismPairTag, pairSign,
        pairState_apply]
      field_simp [hs_ne]; push_cast; ring
  · rcases x with p | p <;> dsimp [prismPairTag, pairSign] <;> split_ifs <;> omega
  · rcases x with p | p <;> simp only [prismPairTag, pairSign, Sum.inl.injEq]
    · by_cases hpa : p = a <;> by_cases hpb : p = b <;> simp [hpa, hpb, hab, hab.symm]
    · simp
  · rcases x with p | p <;> simp only [prismPairTag, pairSign, Sum.inl.injEq]
    · by_cases hpa : p = a <;> by_cases hpb : p = b <;> simp [hpa, hpb, hab, hab.symm]
    · simp
  · rcases x with p | p <;> simp only [prismPairTag, pairSign, Sum.inr.injEq]
    · simp
    · by_cases hpa : p = a <;> by_cases hpb : p = b <;> simp [hpa, hpb, hab, hab.symm]
  · rcases x with p | p <;> simp only [prismPairTag, pairSign, Sum.inr.injEq]
    · simp
    · by_cases hpa : p = a <;> by_cases hpb : p = b <;> simp [hpa, hpb, hab, hab.symm]

private lemma sum_elim_pairState_ne_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) (c : ℝ) :
    Sum.elim (pairState a b) (c • pairState a b) ≠ 0 := fun h0 ↦ by
  have ha := congrFun h0 (.inl a)
  simp only [Sum.elim_inl, Pi.zero_apply, pairState_apply, ↓reduceIte, hab, sub_zero, mul_one]
    at ha
  exact (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0) ha

private lemma not_samePair_of_hasRealPST {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {x y z w : V} (hxy : x ≠ y)
    (hpst : HasRealPST M (pairState x y) (pairState z w)) :
    ¬ ((x = z ∧ y = w) ∨ (x = w ∧ y = z)) := by
  obtain ⟨τ, hτ⟩ := (hasRealPST_def _ _ _).mp hpst
  obtain ⟨hu, hv, hli, _, _, _, _⟩ := (hasRealPSTAt_def _ _ _ τ).mp hτ
  have hne_pm := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  intro h
  rcases (pairState_eq_pm_pairState_iff hxy).mpr h with heq | heq
  · exact hne_pm.1 heq
  · exact hne_pm.2 heq

private lemma not_areStronglyCospectralReal_pairState_inl_of_eigenvector {n : ℕ}
    (kind : GraphMatrixKind) {a b : Fin n} (hab : a ≠ b) {θ c : ℝ}
    (hc_irr : ∀ q : ℚ, c ≠ (q : ℝ))
    (heig : graphMatrix (⊤ : SimpleGraph (Fin n)).complementaryPrism kind *ᵥ
        Sum.elim (pairState a b) (c • pairState a b) =
      θ • Sum.elim (pairState a b) (c • pairState a b))
    {z w : Fin n ⊕ Fin n} (hzw : z ≠ w)
    (hne : ¬ ((.inl a = z ∧ .inl b = w) ∨ (.inl a = w ∧ .inl b = z))) :
    ¬ AreStronglyCospectralReal
      (graphMatrix_isHermitian (⊤ : SimpleGraph (Fin n)).complementaryPrism kind)
      (pairState (.inl a) (.inl b)) (pairState z w) := by
  let v := Sum.elim (pairState a b) (c • pairState a b)
  let hM := graphMatrix_isHermitian (⊤ : SimpleGraph (Fin n)).complementaryPrism kind
  have hθ : θ ∈ hM.spectrumFinset :=
    mem_spectrumFinset_of_eigenvector hM (sum_elim_pairState_ne_zero hab c) heig
  intro hsc
  obtain ⟨δ, hδ, hall⟩ :=
    (areStronglyCospectralReal_pairState_iff hM (Sum.inl_injective.ne hab) hzw hne).mp hsc θ hθ
  obtain ⟨hcoord, hbd, hl1, hln1, _, _⟩ := prism_pair_coord_helpers hab c
  have hmul : Real.sqrt 2 * (v (.inl a) - v (.inl b)) = Real.sqrt 2 * (δ * (v z - v w)) :=
    congrArg (Real.sqrt 2 * ·) (hall v heig)
  have hlhs : Real.sqrt 2 * (v (.inl a) - v (.inl b)) = 2 := by
    rw [mul_sub, hcoord (.inl a), hcoord (.inl b)]
    simp [prismPairTag, pairSign, hab, hab.symm]; norm_num
  have hrhs : Real.sqrt 2 * (δ * (v z - v w)) =
      δ * ((((prismPairTag a b z).1 - (prismPairTag a b w).1 : ℤ) : ℝ) +
        (((prismPairTag a b z).2 - (prismPairTag a b w).2 : ℤ) : ℝ) * c) := by
    rw [← mul_assoc, mul_comm (Real.sqrt 2) δ, mul_assoc, mul_sub, hcoord z, hcoord w]
    push_cast; ring
  let k : ℤ := (prismPairTag a b z).1 - (prismPairTag a b w).1
  let m : ℤ := (prismPairTag a b z).2 - (prismPairTag a b w).2
  let δZ : ℤ := if δ = 1 then 1 else -1
  have hδR : δ = (δZ : ℝ) ∧ (δZ : ℝ) ^ 2 = 1 := by rcases hδ with rfl | rfl <;> simp [δZ]
  have heq : (2 * (δZ : ℝ) - (k : ℝ)) = (m : ℝ) * c := by
    have h0 : (2 : ℝ) = (δZ : ℝ) * ((k : ℝ) + (m : ℝ) * c) := by
      simpa [k, m, hδR.1] using hlhs.symm.trans (hmul.trans hrhs)
    have h1 := congrArg ((δZ : ℝ) * ·) h0
    rw [← mul_assoc (δZ : ℝ) (δZ : ℝ), ← sq, hδR.2, one_mul] at h1
    linarith
  by_cases hm0 : m = 0
  · rw [hm0, Int.cast_zero, zero_mul] at heq
    have hk2 : 2 * δZ = k := by exact_mod_cast sub_eq_zero.mp heq
    rcases hbd z with ⟨hz1, hz2, _, _⟩; rcases hbd w with ⟨hw1, hw2, _, _⟩
    rcases hδ with rfl | rfl
    · have hdz : δZ = 1 := by simp [δZ]
      exact hne (Or.inl ⟨((hl1 z).mp (by dsimp [k] at hk2; omega)).symm,
        ((hln1 w).mp (by dsimp [k] at hk2; omega)).symm⟩)
    · have hdz : δZ = -1 := by dsimp [δZ]; norm_num
      exact hne (Or.inr ⟨((hl1 w).mp (by dsimp [k] at hk2; omega)).symm,
        ((hln1 z).mp (by dsimp [k] at hk2; omega)).symm⟩)
  · exact hc_irr ((2 * δZ - k : ℚ) / (m : ℚ)) (by
      have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast]
      field_simp [hmR]; linarith)

private lemma not_areStronglyCospectralReal_pairState_inr_of_eigenvector {n : ℕ}
    (kind : GraphMatrixKind) {a b : Fin n} (hab : a ≠ b) {θ c : ℝ}
    (hc_irr : ∀ q : ℚ, c ≠ (q : ℝ))
    (heig : graphMatrix (⊤ : SimpleGraph (Fin n)).complementaryPrism kind *ᵥ
        Sum.elim (pairState a b) (c • pairState a b) =
      θ • Sum.elim (pairState a b) (c • pairState a b))
    {z w : Fin n ⊕ Fin n} (hzw : z ≠ w)
    (hne : ¬ ((.inr a = z ∧ .inr b = w) ∨ (.inr a = w ∧ .inr b = z))) :
    ¬ AreStronglyCospectralReal
      (graphMatrix_isHermitian (⊤ : SimpleGraph (Fin n)).complementaryPrism kind)
      (pairState (.inr a) (.inr b)) (pairState z w) := by
  let v := Sum.elim (pairState a b) (c • pairState a b)
  let hM := graphMatrix_isHermitian (⊤ : SimpleGraph (Fin n)).complementaryPrism kind
  have hθ : θ ∈ hM.spectrumFinset :=
    mem_spectrumFinset_of_eigenvector hM (sum_elim_pairState_ne_zero hab c) heig
  intro hsc
  obtain ⟨δ, hδ, hall⟩ :=
    (areStronglyCospectralReal_pairState_iff hM (Sum.inr_injective.ne hab) hzw hne).mp hsc θ hθ
  obtain ⟨hcoord, hbd, _, _, hr1, hrn1⟩ := prism_pair_coord_helpers hab c
  have hmul : Real.sqrt 2 * (v (.inr a) - v (.inr b)) = Real.sqrt 2 * (δ * (v z - v w)) :=
    congrArg (Real.sqrt 2 * ·) (hall v heig)
  have hlhs : Real.sqrt 2 * (v (.inr a) - v (.inr b)) = 2 * c := by
    rw [mul_sub, hcoord (.inr a), hcoord (.inr b)]
    simp [prismPairTag, pairSign, hab, hab.symm]; ring
  have hrhs : Real.sqrt 2 * (δ * (v z - v w)) =
      δ * ((((prismPairTag a b z).1 - (prismPairTag a b w).1 : ℤ) : ℝ) +
        (((prismPairTag a b z).2 - (prismPairTag a b w).2 : ℤ) : ℝ) * c) := by
    rw [← mul_assoc, mul_comm (Real.sqrt 2) δ, mul_assoc, mul_sub, hcoord z, hcoord w]
    push_cast; ring
  let k : ℤ := (prismPairTag a b z).1 - (prismPairTag a b w).1
  let m : ℤ := (prismPairTag a b z).2 - (prismPairTag a b w).2
  let δZ : ℤ := if δ = 1 then 1 else -1
  have hδR : δ = (δZ : ℝ) ∧ (δZ : ℝ) ^ 2 = 1 := by rcases hδ with rfl | rfl <;> simp [δZ]
  have heq : (2 * (δZ : ℝ) - (m : ℝ)) * c = (k : ℝ) := by
    have h0 : 2 * c = (δZ : ℝ) * ((k : ℝ) + (m : ℝ) * c) := by
      simpa [k, m, hδR.1] using hlhs.symm.trans (hmul.trans hrhs)
    have h1 := congrArg ((δZ : ℝ) * ·) h0
    rw [← mul_assoc (δZ : ℝ) (δZ : ℝ), ← sq, hδR.2, one_mul] at h1
    linarith
  by_cases hm0 : 2 * δZ - m = 0
  · rcases hbd z with ⟨_, _, hz1, hz2⟩; rcases hbd w with ⟨_, _, hw1, hw2⟩
    rcases hδ with rfl | rfl
    · have hdz : δZ = 1 := by simp [δZ]
      exact hne (Or.inl ⟨((hr1 z).mp (by dsimp [m] at hm0; omega)).symm,
        ((hrn1 w).mp (by dsimp [m] at hm0; omega)).symm⟩)
    · have hdz : δZ = -1 := by dsimp [δZ]; norm_num
      exact hne (Or.inr ⟨((hr1 w).mp (by dsimp [m] at hm0; omega)).symm,
        ((hrn1 z).mp (by dsimp [m] at hm0; omega)).symm⟩)
  · exact hc_irr ((k : ℚ) / (2 * δZ - m : ℚ)) (by
      have hmR : (2 * (δZ : ℝ) - (m : ℝ)) ≠ 0 := by exact_mod_cast hm0
      simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast]
      field_simp [hmR]; linarith)

private lemma hasRealPST_pairState_elim_of_sameCopy_irr {n : ℕ} (kind : GraphMatrixKind)
    {a b : Fin n} (hab : a ≠ b) {θ c : ℝ} (hc_irr : ∀ q : ℚ, c ≠ (q : ℝ))
    (heig : graphMatrix (⊤ : SimpleGraph (Fin n)).complementaryPrism kind *ᵥ
        Sum.elim (pairState a b) (c • pairState a b) =
      θ • Sum.elim (pairState a b) (c • pairState a b))
    {z w : Fin n ⊕ Fin n} (hzw : z ≠ w) :
    ¬ HasRealPST (graphMatrix (⊤ : SimpleGraph (Fin n)).complementaryPrism kind)
        (pairState (.inl a) (.inl b)) (pairState z w) ∧
    ¬ HasRealPST (graphMatrix (⊤ : SimpleGraph (Fin n)).complementaryPrism kind)
        (pairState (.inr a) (.inr b)) (pairState z w) := by
  let hM := graphMatrix_isHermitian (⊤ : SimpleGraph (Fin n)).complementaryPrism kind
  refine ⟨fun hpst ↦ not_areStronglyCospectralReal_pairState_inl_of_eigenvector kind hab hc_irr
      heig hzw (not_samePair_of_hasRealPST (Sum.inl_injective.ne hab) hpst)
      (hpst.areStronglyCospectralReal hM),
    fun hpst ↦ not_areStronglyCospectralReal_pairState_inr_of_eigenvector kind hab hc_irr
      heig hzw (not_samePair_of_hasRealPST (Sum.inr_injective.ne hab) hpst)
      (hpst.areStronglyCospectralReal hM)⟩

end Helpers

/-! ### 2. Adjacency Non-Existence -/

section AdjacencyPST

private lemma adj_alphaPos_coeff_irr (q : ℚ) :
    SimpleGraph.prismAdjAlphaPos (-1) - (-1) ≠ (q : ℝ) := by
  intro hq
  rw [SimpleGraph.prismAdjAlphaPos_def] at hq
  have h5 : ((2 * (-1 : ℝ) + 1) ^ 2 + 4 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [h5] at hq
  exact sqrt_nat_ne_rat not_isSquare_five (2 * q - 1) (by push_cast; linarith)

private lemma adj_alphaNeg_coeff_irr (q : ℚ) :
    SimpleGraph.prismAdjAlphaNeg (-1) - (-1) ≠ (q : ℝ) := by
  intro hq
  rw [SimpleGraph.prismAdjAlphaNeg_def] at hq
  have h5 : ((2 * (-1 : ℝ) + 1) ^ 2 + 4 : ℝ) = ((5 : ℕ) : ℝ) := by norm_num
  rw [h5] at hq
  exact sqrt_nat_ne_rat not_isSquare_five (1 - 2 * q) (by push_cast; linarith)

private lemma adj_beta_coeff_ne_one {n : ℕ} (hn : 2 ≤ n) (r : ℝ)
    (hr : r = SimpleGraph.prismAdjBetaPos n (n - 1) ∨
      r = SimpleGraph.prismAdjBetaNeg n (n - 1)) :
    r - ((n - 1 : ℕ) : ℝ) ≠ 1 := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsq : Real.sqrt (((n : ℝ) - 1 - 2 * ((n : ℝ) - 1)) ^ 2 + 4) ^ 2 =
      ((n : ℝ) - 1) ^ 2 + 4 := by
    rw [Real.sq_sqrt (by positivity)]; ring
  have hquad : r * (r - ((n : ℝ) - 1)) = 1 := by
    rcases hr with rfl | rfl
    · rw [SimpleGraph.prismAdjBetaPos_def, hn1]; nlinarith [hsq]
    · rw [SimpleGraph.prismAdjBetaNeg_def, hn1]; nlinarith [hsq]
  intro h1
  have hr1 : r - ((n : ℝ) - 1) = 1 := by rw [← hn1]; exact h1
  rw [hr1, mul_one] at hquad
  have : (n : ℝ) = 1 := by linarith
  have : n = 1 := by exact_mod_cast this
  omega

/-- For `n ≥ 2`, the complementary prism `K_n \overline{K_n}` admits no perfect pair state
transfer with respect to the adjacency matrix. -/
theorem complete_complementaryPrism_not_hasPairPST_adj {n : ℕ} (hn : 2 ≤ n) :
    ¬ HasPairPST (⊤ : SimpleGraph (Fin n)).complementaryPrism .adj := by
  intro hpst
  obtain ⟨x, y, z, w, hxy, hzw, hreal⟩ := (hasPairPST_def _ _).mp hpst
  let G : SimpleGraph (Fin n) := ⊤
  let hM := graphMatrix_isHermitian G.complementaryPrism .adj
  have has_alphaPos_eig (a b : Fin n) :
      graphMatrix G.complementaryPrism .adj *ᵥ
          Sum.elim (pairState a b) ((SimpleGraph.prismAdjAlphaPos (-1) - (-1)) • pairState a b) =
        SimpleGraph.prismAdjAlphaPos (-1) •
          Sum.elim (pairState a b)
            ((SimpleGraph.prismAdjAlphaPos (-1) - (-1)) • pairState a b) := by
    rw [graphMatrix_adj]
    exact G.adjMatrix_complementaryPrism_mulVec_prismAdjAlphaPos
      (pairState_dotProduct_ones a b) (pairState_top_adj_mulVec a b)
  have has_alphaNeg_eig (a b : Fin n) :
      graphMatrix G.complementaryPrism .adj *ᵥ
          Sum.elim (pairState a b) ((SimpleGraph.prismAdjAlphaNeg (-1) - (-1)) • pairState a b) =
        SimpleGraph.prismAdjAlphaNeg (-1) •
          Sum.elim (pairState a b)
            ((SimpleGraph.prismAdjAlphaNeg (-1) - (-1)) • pairState a b) := by
    rw [graphMatrix_adj]
    exact G.adjMatrix_complementaryPrism_mulVec_prismAdjAlphaNeg
      (pairState_dotProduct_ones a b) (pairState_top_adj_mulVec a b)
  have opp_case : ∀ a b' : Fin n,
      ¬ HasRealPST (graphMatrix G.complementaryPrism .adj) (pairState (.inl a) (.inr b'))
        (pairState z w) := fun a b' hp ↦ by
    obtain ⟨d, hda⟩ := exists_fin_ne hn a
    have hreg := top_isRegularOfDegree (n := n)
    have hαPos := mem_activeEigenvalues_pairState_inl_inr .adj hda.symm b'
      adj_alphaPos_coeff_irr (has_alphaPos_eig a d)
    have hαNeg := mem_activeEigenvalues_pairState_inl_inr .adj hda.symm b'
      adj_alphaNeg_coeff_irr (has_alphaNeg_eig a d)
    have mem_beta : ∀ {r : ℝ},
        (r = SimpleGraph.prismAdjBetaPos n (n - 1) ∨
          r = SimpleGraph.prismAdjBetaNeg n (n - 1)) →
        (graphMatrix G.complementaryPrism .adj *ᵥ
          Sum.elim (1 : Fin n → ℝ) ((r - ((n - 1 : ℕ) : ℝ)) • (1 : Fin n → ℝ)) =
          r • Sum.elim (1 : Fin n → ℝ) ((r - ((n - 1 : ℕ) : ℝ)) • (1 : Fin n → ℝ))) →
        r ∈ hM.activeEigenvalues (WithLp.toLp 2 (pairState (.inl a) (.inr b'))) := by
      intro r hr heig
      refine (mem_activeEigenvalues_iff_exists_eigenvector hM _ r).mpr ⟨_, heig, ?_⟩
      rw [pairState_dotProduct]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      have hne1 := adj_beta_coeff_ne_one hn r hr
      exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne1.symm)
    have hβPos := mem_beta (Or.inl rfl) (by
      rw [graphMatrix_adj]; simpa [Fintype.card_fin] using
        hreg.adjMatrix_complementaryPrism_mulVec_prismAdjBetaPos)
    have hβNeg := mem_beta (Or.inr rfl) (by
      rw [graphMatrix_adj]; simpa [Fintype.card_fin] using
        hreg.adjMatrix_complementaryPrism_mulVec_prismAdjBetaNeg)
    have hdiff : SimpleGraph.prismAdjAlphaPos (-1) - SimpleGraph.prismAdjAlphaNeg (-1) =
        Real.sqrt ((5 : ℕ) : ℝ) := by
      rw [SimpleGraph.prismAdjAlphaPos_def, SimpleGraph.prismAdjAlphaNeg_def]
      norm_num; ring
    have hsum : (SimpleGraph.prismAdjBetaPos n (n - 1) - SimpleGraph.prismAdjAlphaPos (-1)) +
        (SimpleGraph.prismAdjBetaNeg n (n - 1) - SimpleGraph.prismAdjAlphaNeg (-1)) =
        ((n : ℤ) : ℝ) := by
      rw [SimpleGraph.prismAdjBetaPos_def, SimpleGraph.prismAdjBetaNeg_def,
        SimpleGraph.prismAdjAlphaPos_def, SimpleGraph.prismAdjAlphaNeg_def]
      push_cast; ring
    exact not_isPeriodicReal_of_alpha_beta hM (isRealPureState_pairState Sum.inl_ne_inr).ne_zero
      (SimpleGraph.prismAdjAlphaNeg_lt_prismAdjAlphaPos (-1)) hαPos hαNeg hβPos hβNeg
      not_isSquare_five hdiff (by omega : (n : ℤ) ≠ 0) hsum (hp.isPeriodicReal hM)
  rcases x with a | a <;> rcases y with b | b
  · exact (hasRealPST_pairState_elim_of_sameCopy_irr .adj (fun h ↦ hxy (congrArg Sum.inl h))
      adj_alphaPos_coeff_irr (has_alphaPos_eig a b) hzw).1 hreal
  · exact opp_case a b hreal
  · exact opp_case b a (hasRealPST_pairState_swap_left hreal)
  · exact (hasRealPST_pairState_elim_of_sameCopy_irr .adj (fun h ↦ hxy (congrArg Sum.inr h))
      adj_alphaPos_coeff_irr (has_alphaPos_eig a b) hzw).2 hreal

end AdjacencyPST

/-! ### 3. Laplacian Pair PST Characterization -/

section LaplacianPST

private lemma pathGraph_four_lap_mulVec (a b c d : ℝ) :
    graphMatrix (SimpleGraph.pathGraph 4) .lap *ᵥ ![a, b, c, d] =
      ![a - b, 2 * b - a - c, 2 * c - b - d, d - c] := by
  have hdeg (i : Fin 4) (S : Finset (Fin 4))
      (hS : ∀ j, (SimpleGraph.pathGraph 4).Adj i j ↔ j ∈ S) :
      (SimpleGraph.pathGraph 4).degree i = S.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext j; simp [SimpleGraph.mem_neighborFinset, hS]
  have h0 : (SimpleGraph.pathGraph 4).degree 0 = 1 := hdeg 0 {1} (by decide)
  have h1 : (SimpleGraph.pathGraph 4).degree 1 = 2 := hdeg 1 {0, 2} (by decide)
  have h2 : (SimpleGraph.pathGraph 4).degree 2 = 2 := hdeg 2 {1, 3} (by decide)
  have h3 : (SimpleGraph.pathGraph 4).degree 3 = 1 := hdeg 3 {2} (by decide)
  ext i
  fin_cases i <;>
    simp [graphMatrix_lap, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, h0, h1, h2, h3] <;> ring

/-- The path graph on four vertices exhibits Laplacian PST between `pairState 0 1` and
`pairState 2 3` at time `π / √2`. -/
theorem pathGraph_four_pairPST_lap :
    HasRealPSTAt (graphMatrix (SimpleGraph.pathGraph 4) .lap)
      (pairState 0 1) (pairState 2 3) (Real.pi / Real.sqrt 2) := by
  let s : ℝ := Real.sqrt 2
  have hs0 : s ≠ 0 := by dsimp [s]; positivity
  have hs2 : s * s = 2 := Real.mul_self_sqrt (by norm_num)
  let L := graphMatrix (SimpleGraph.pathGraph 4) .lap
  have hL : L.IsHermitian := graphMatrix_isHermitian (SimpleGraph.pathGraph 4) .lap
  let v₁ : Fin 4 → ℝ := ![1, -1, -1, 1]
  let v₂ : Fin 4 → ℝ := ![1, s - 1, 1 - s, -1]
  let v₃ : Fin 4 → ℝ := ![1, -s - 1, s + 1, -1]
  have hv₁ : L *ᵥ v₁ = (2 : ℝ) • v₁ := by
    rw [pathGraph_four_lap_mulVec]
    ext i; fin_cases i <;> simp [v₁] <;> ring
  have hv₂ : L *ᵥ v₂ = (2 - s) • v₂ := by
    rw [pathGraph_four_lap_mulVec]
    ext i; fin_cases i <;> simp [v₂] <;> linarith [hs2]
  have hv₃ : L *ᵥ v₃ = (2 + s) • v₃ := by
    rw [pathGraph_four_lap_mulVec]
    ext i; fin_cases i <;> simp [v₃] <;> linarith [hs2]
  let τ : ℝ := Real.pi / s
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let γ : ℂ := -Complex.exp (((Real.pi * s : ℝ) : ℂ) * Complex.I)
  have hγ : ‖γ‖ = 1 := by
    simp only [γ, norm_neg, Complex.norm_exp_ofReal_mul_I]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs2C : (s : ℂ) * (s : ℂ) = 2 := by exact_mod_cast hs2
  have hexp_1 : Complex.exp (Complex.I * (τ : ℂ) * ((2 : ℝ) : ℂ)) = -γ := by
    have harg : Complex.I * (τ : ℂ) * ((2 : ℝ) : ℂ) =
        ((Real.pi * s : ℝ) : ℂ) * Complex.I := by
      dsimp [τ]; push_cast; rw [← hs2C]; field_simp [hsC]
    rw [harg]; simp [γ]
  have hexp_2 : Complex.exp (Complex.I * (τ : ℂ) * ((2 - s : ℝ) : ℂ)) = γ := by
    have harg : Complex.I * (τ : ℂ) * ((2 - s : ℝ) : ℂ) =
        ((Real.pi * s : ℝ) : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I := by
      dsimp [τ]; push_cast; rw [← hs2C]; field_simp [hsC]
    rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
  have hexp_3 : Complex.exp (Complex.I * (τ : ℂ) * ((2 + s : ℝ) : ℂ)) = γ := by
    have harg : Complex.I * (τ : ℂ) * ((2 + s : ℝ) : ℂ) =
        ((Real.pi * s : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
      dsimp [τ]; push_cast; rw [← hs2C]; field_simp [hsC]
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; simp [γ]
  have hdecom : pairState (0 : Fin 4) 1 = (1 / (4 * s)) • (2 • v₁ + v₂ + v₃) := by
    ext i; fin_cases i <;> simp [pairState_apply, v₁, v₂, v₃, s] <;> field_simp [hs0] <;> ring
  have hdecomC : Complex.ofReal ∘ pairState (0 : Fin 4) 1 =
      (((1 / (4 * s) : ℝ) : ℂ)) •
        ((2 : ℂ) • (Complex.ofReal ∘ v₁) + (Complex.ofReal ∘ v₂) + (Complex.ofReal ∘ v₃)) := by
    ext i; simpa using congrArg Complex.ofReal (congrFun hdecom i)
  have hwalk : matrixWalk L τ *ᵥ (Complex.ofReal ∘ pairState (0 : Fin 4) 1) =
      γ • (Complex.ofReal ∘ pairState (2 : Fin 4) 3) := by
    rw [hdecomC, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      matrixWalk_mulVec_eigenvector hL hv₁ τ, matrixWalk_mulVec_eigenvector hL hv₂ τ,
      matrixWalk_mulVec_eigenvector hL hv₃ τ, hexp_1, hexp_2, hexp_3]
    ext i; fin_cases i <;>
      simp [v₁, v₂, v₃, pairState_apply, s] <;> field_simp [hsC] <;> ring
  have hli : LinearIndependent ℝ ![pairState (0 : Fin 4) 1, pairState 2 3] :=
    (linearIndependent_pair_iff_ne_pm (isRealPureState_pairState (by decide))
      (isRealPureState_pairState (by decide))).mpr
      ⟨fun h ↦ by simpa [pairState_apply] using congrFun h 0,
       fun h ↦ by simpa [pairState_apply] using congrFun h 0⟩
  exact (hasRealPSTAt_def L (pairState 0 1) (pairState 2 3) τ).mpr
    ⟨isRealPureState_pairState (by decide), isRealPureState_pairState (by decide), hli, hτ,
      γ, hγ, hwalk⟩

private lemma lap_alphaPos_coeff_irr {n : ℕ} (hn : 1 ≤ n) (q : ℚ) :
    ((n : ℝ) + 1 - SimpleGraph.prismLapAlphaPos n n) ≠ (q : ℝ) := by
  intro hq
  rw [SimpleGraph.prismLapAlphaPos_def] at hq
  have hrad : ((n : ℝ) - 2 * (n : ℝ)) ^ 2 + 4 = ((n ^ 2 + 4 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hrad] at hq
  exact sqrt_nat_ne_rat (not_isSquare_add_four_of_pos hn) ((n : ℚ) - 2 * q) (by
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]; linarith)

private lemma lap_alphaNeg_coeff_irr {n : ℕ} (hn : 1 ≤ n) (q : ℚ) :
    ((n : ℝ) + 1 - SimpleGraph.prismLapAlphaNeg n n) ≠ (q : ℝ) := by
  intro hq
  rw [SimpleGraph.prismLapAlphaNeg_def] at hq
  have hrad : ((n : ℝ) - 2 * (n : ℝ)) ^ 2 + 4 = ((n ^ 2 + 4 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hrad] at hq
  exact sqrt_nat_ne_rat (not_isSquare_add_four_of_pos hn) (2 * q - (n : ℚ)) (by
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]; linarith)

/-- The complementary prism `K_n \overline{K_n}` admits perfect pair state transfer with respect
to the Laplacian matrix if and only if `n = 2`. -/
theorem complete_complementaryPrism_hasPairPST_lap_iff (n : ℕ) :
    HasPairPST (⊤ : SimpleGraph (Fin n)).complementaryPrism .lap ↔ n = 2 := by
  constructor
  · intro hpst
    by_contra hne2
    rcases Nat.lt_trichotomy n 2 with hlt | heq | hgt
    · exact not_hasPairPST_of_card_le_two _ .lap (by simp; omega) hpst
    · exact hne2 heq
    · obtain ⟨x, y, z, w, hxy, hzw, hreal⟩ := (hasPairPST_def _ _).mp hpst
      let G : SimpleGraph (Fin n) := ⊤
      let hM := graphMatrix_isHermitian G.complementaryPrism .lap
      have has_alphaPos_eig (a b : Fin n) :
          graphMatrix G.complementaryPrism .lap *ᵥ
              Sum.elim (pairState a b)
                (((n : ℝ) + 1 - SimpleGraph.prismLapAlphaPos n n) • pairState a b) =
            SimpleGraph.prismLapAlphaPos n n •
              Sum.elim (pairState a b)
                (((n : ℝ) + 1 - SimpleGraph.prismLapAlphaPos n n) • pairState a b) := by
        rw [graphMatrix_lap]
        simpa [Fintype.card_fin] using
          G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaPos
            (pairState_dotProduct_ones a b) (pairState_top_lap_mulVec a b)
      have has_alphaNeg_eig (a b : Fin n) :
          graphMatrix G.complementaryPrism .lap *ᵥ
              Sum.elim (pairState a b)
                (((n : ℝ) + 1 - SimpleGraph.prismLapAlphaNeg n n) • pairState a b) =
            SimpleGraph.prismLapAlphaNeg n n •
              Sum.elim (pairState a b)
                (((n : ℝ) + 1 - SimpleGraph.prismLapAlphaNeg n n) • pairState a b) := by
        rw [graphMatrix_lap]
        simpa [Fintype.card_fin] using
          G.lapMatrix_complementaryPrism_mulVec_prismLapAlphaNeg
            (pairState_dotProduct_ones a b) (pairState_top_lap_mulVec a b)
      have opp_case : ∀ a b' : Fin n,
          ¬ HasRealPST (graphMatrix G.complementaryPrism .lap) (pairState (.inl a) (.inr b'))
            (pairState z w) := fun a b' hp ↦ by
        obtain ⟨d, hda⟩ := exists_fin_ne (by omega : 2 ≤ n) a
        have hαPos := mem_activeEigenvalues_pairState_inl_inr .lap hda.symm b'
          (lap_alphaPos_coeff_irr (by omega : 1 ≤ n)) (has_alphaPos_eig a d)
        have hαNeg := mem_activeEigenvalues_pairState_inl_inr .lap hda.symm b'
          (lap_alphaNeg_coeff_irr (by omega : 1 ≤ n)) (has_alphaNeg_eig a d)
        have h2 : (2 : ℝ) ∈
            hM.activeEigenvalues (WithLp.toLp 2 (pairState (.inl a) (.inr b'))) := by
          refine (mem_activeEigenvalues_iff_exists_eigenvector hM _ 2).mpr
            ⟨Sum.elim (1 : Fin n → ℝ) (-1 : Fin n → ℝ), ?_, ?_⟩
          · rw [graphMatrix_lap]; exact G.lapMatrix_complementaryPrism_mulVec_two
          · rw [pairState_dotProduct]
            simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.neg_apply]
            positivity
        refine not_isPeriodicReal_of_ratio_irrational hM
          (isRealPureState_pairState Sum.inl_ne_inr).ne_zero
          hαPos h2 hαPos hαNeg (SimpleGraph.prismLapAlphaNeg_lt_prismLapAlphaPos n n).ne'
          (fun q hq ↦ ?_) (hp.isPeriodicReal hM)
        rw [SimpleGraph.prismLapAlphaPos_def, SimpleGraph.prismLapAlphaNeg_def] at hq
        have hrad : ((n : ℝ) - 2 * (n : ℝ)) ^ 2 + 4 = ((n ^ 2 + 4 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hrad] at hq
        have hsqrt_pos : 0 < Real.sqrt ((n ^ 2 + 4 : ℕ) : ℝ) := by positivity
        have heq_mul : (2 * (q : ℝ) - 1) * Real.sqrt ((n ^ 2 + 4 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          have hq' : (((n : ℝ) - 2 + Real.sqrt ((n ^ 2 + 4 : ℕ) : ℝ)) / 2) /
              Real.sqrt ((n ^ 2 + 4 : ℕ) : ℝ) = (q : ℝ) := by
            convert hq using 2 <;> ring
          field_simp [hsqrt_pos.ne'] at hq'
          linarith
        have hq0 : 2 * q - 1 ≠ 0 := fun hz ↦ by
          have hzR : 2 * (q : ℝ) - 1 = 0 := by exact_mod_cast hz
          rw [hzR, zero_mul] at heq_mul
          have hn2 : (n : ℝ) = 2 := by linarith
          have : n = 2 := by exact_mod_cast hn2
          omega
        exact sqrt_nat_ne_rat (not_isSquare_add_four_of_pos (by omega : 1 ≤ n))
          (((n : ℚ) - 2) / (2 * q - 1)) (by
            have hqR : 2 * (q : ℝ) - 1 ≠ 0 := by exact_mod_cast hq0
            simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
              Rat.cast_one]
            field_simp [hqR]; linarith)
      rcases x with a | a <;> rcases y with b | b
      · exact (hasRealPST_pairState_elim_of_sameCopy_irr .lap (fun h ↦ hxy (congrArg Sum.inl h))
          (lap_alphaPos_coeff_irr (by omega : 1 ≤ n)) (has_alphaPos_eig a b) hzw).1 hreal
      · exact opp_case a b hreal
      · exact opp_case b a (hasRealPST_pairState_swap_left hreal)
      · exact (hasRealPST_pairState_elim_of_sameCopy_irr .lap (fun h ↦ hxy (congrArg Sum.inr h))
          (lap_alphaPos_coeff_irr (by omega : 1 ≤ n)) (has_alphaPos_eig a b) hzw).2 hreal
  · rintro rfl
    exact (iso_hasPairPST_iff SimpleGraph.topFinTwoComplementaryPrismIsoPathGraphFour .lap).mpr
      ((hasPairPST_def _ _).mpr ⟨0, 1, 2, 3, by decide, by decide,
        (hasRealPST_def _ _ _).mpr ⟨Real.pi / Real.sqrt 2, pathGraph_four_pairPST_lap⟩⟩)

end LaplacianPST

/-! ### 4. Signless Laplacian Pair PST Characterization (Theorem L660) -/

section SignlessLaplacianPST

/-- At time `π / 2`, `K_2 \overline{K_2}` exhibits signless Laplacian PST between the pair
states on its two copies. -/
theorem top_fin_two_complementaryPrism_pairPSTAt_signless :
    HasRealPSTAt (graphMatrix (⊤ : SimpleGraph (Fin 2)).complementaryPrism .signless)
      (Sum.elim (pairState (0 : Fin 2) 1) 0) (Sum.elim 0 (pairState (0 : Fin 2) 1))
      (Real.pi / 2) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let u : Fin 2 → ℝ := pairState 0 1
  have hu : IsRealPureState u := isRealPureState_pairState (by decide)
  have hu1 : u ⬝ᵥ (1 : Fin 2 → ℝ) = 0 := pairState_dotProduct_ones 0 1
  have hG : graphMatrix G .signless *ᵥ u = (0 : ℝ) • u := by
    rw [graphMatrix_signless, pairState_top_signless_mulVec]; norm_num
  have hG' : G.signlessLapMatrix ℝ *ᵥ u = (0 : ℝ) • u := by
    rwa [graphMatrix_signless] at hG
  have hGc : graphMatrix Gᶜ .signless *ᵥ u = (0 : ℝ) • u := by
    rw [graphMatrix_signless,
      G.signlessLapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hG']
    norm_num
  have hfix : IsFixedRealState (graphMatrix G .signless) u :=
    (isFixedRealState_iff_eigenvector (graphMatrix_isHermitian G .signless) u).mpr
      ⟨hu.ne_zero, 0, hG⟩
  simpa using complementaryPrism_hasRealPSTAt_odd_pi_div_two G .signless hu hfix hu1 hG hGc 0

/-- At time `π / 2`, `P_4` exhibits signless Laplacian PST between `pairState 0 3` and
`pairState 1 2`. -/
theorem pathGraph_four_pairPST_signless :
    HasRealPSTAt (graphMatrix (SimpleGraph.pathGraph 4) .signless)
      (pairState 0 3) (pairState 1 2) (Real.pi / 2) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let e := SimpleGraph.topFinTwoComplementaryPrismIsoPathGraphFour
  have hpst := top_fin_two_complementaryPrism_pairPSTAt_signless.symm
    (graphMatrix_isHermitian G.complementaryPrism .signless)
  have htr := (iso_hasRealPSTAt_iff e .signless
    (Sum.elim (0 : Fin 2 → ℝ) (pairState (0 : Fin 2) 1))
    (Sum.elim (pairState (0 : Fin 2) 1) (0 : Fin 2 → ℝ)) (Real.pi / 2)).mp hpst
  rwa [show Sum.elim (0 : Fin 2 → ℝ) (pairState (0 : Fin 2) 1) ∘ e.symm =
        pairState (0 : Fin 4) 3 from by
      ext i; fin_cases i <;> simp [e, pairState_apply],
    show Sum.elim (pairState (0 : Fin 2) 1) (0 : Fin 2 → ℝ) ∘ e.symm =
        pairState (1 : Fin 4) 2 from by
      ext i; fin_cases i <;> simp [e, pairState_apply]] at htr

private lemma signless_alphaPos_coeff_irr {n : ℕ} (hn : 3 ≤ n) (q : ℚ) :
    (SimpleGraph.prismSignlessAlphaPos n ((n : ℝ) - 2) - (((n : ℝ) - 2) + 1)) ≠ (q : ℝ) := by
  intro hq
  rw [SimpleGraph.prismSignlessAlphaPos_def] at hq
  have hm : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hrad : ((n : ℝ) - 2 * (((n : ℝ) - 2) + 1)) ^ 2 + 4 =
      (((n - 2) ^ 2 + 4 : ℕ) : ℝ) := by
    push_cast; rw [hm]; ring
  rw [hrad] at hq
  exact sqrt_nat_ne_rat (not_isSquare_add_four_of_pos (by omega : 1 ≤ n - 2))
    (2 * q + (n : ℚ) - 2) (by
      simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      linarith)

private lemma signless_alphaNeg_coeff_irr {n : ℕ} (hn : 3 ≤ n) (q : ℚ) :
    (SimpleGraph.prismSignlessAlphaNeg n ((n : ℝ) - 2) - (((n : ℝ) - 2) + 1)) ≠ (q : ℝ) := by
  intro hq
  rw [SimpleGraph.prismSignlessAlphaNeg_def] at hq
  have hm : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hrad : ((n : ℝ) - 2 * (((n : ℝ) - 2) + 1)) ^ 2 + 4 =
      (((n - 2) ^ 2 + 4 : ℕ) : ℝ) := by
    push_cast; rw [hm]; ring
  rw [hrad] at hq
  exact sqrt_nat_ne_rat (not_isSquare_add_four_of_pos (by omega : 1 ≤ n - 2))
    (2 - (n : ℚ) - 2 * q) (by
      simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      linarith)

private lemma signless_beta_coeff_ne_one {n : ℕ} (hn : 3 ≤ n) (r : ℝ)
    (hr : r = SimpleGraph.prismSignlessBetaPos n (n - 1) ∨
      r = SimpleGraph.prismSignlessBetaNeg n (n - 1)) :
    r - 2 * ((n - 1 : ℕ) : ℝ) - 1 ≠ 1 := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsq : Real.sqrt (((n : ℝ) - 1 - 2 * ((n - 1 : ℕ) : ℝ)) ^ 2 + 1) ^ 2 =
      ((n : ℝ) - 1) ^ 2 + 1 := by
    rw [Real.sq_sqrt (by positivity), hn1]; ring
  have hquad : (r - (2 * (n : ℝ) - 1)) * (r - 1) = 1 := by
    rcases hr with rfl | rfl
    · rw [SimpleGraph.prismSignlessBetaPos_def]; nlinarith [hsq]
    · rw [SimpleGraph.prismSignlessBetaNeg_def]; nlinarith [hsq]
  intro h1
  have hr2n : r = 2 * (n : ℝ) := by linarith [hn1]
  rw [hr2n] at hquad
  have : (n : ℝ) = 1 := by linarith
  have : n = 1 := by exact_mod_cast this
  omega

/-- The complementary prism `K_n \overline{K_n}` admits perfect pair state transfer with respect
to the signless Laplacian matrix if and only if `n = 2`. -/
theorem complete_complementaryPrism_hasPairPST_signless_iff (n : ℕ) :
    HasPairPST (⊤ : SimpleGraph (Fin n)).complementaryPrism .signless ↔ n = 2 := by
  constructor
  · intro hpst
    by_contra hne2
    rcases Nat.lt_trichotomy n 2 with hlt | heq | hgt
    · exact not_hasPairPST_of_card_le_two _ .signless (by simp; omega) hpst
    · exact hne2 heq
    · obtain ⟨x, y, z, w, hxy, hzw, hreal⟩ := (hasPairPST_def _ _).mp hpst
      let G : SimpleGraph (Fin n) := ⊤
      let hM := graphMatrix_isHermitian G.complementaryPrism .signless
      have has_alphaPos_eig (a b : Fin n) :
          graphMatrix G.complementaryPrism .signless *ᵥ
              Sum.elim (pairState a b)
                ((SimpleGraph.prismSignlessAlphaPos n ((n : ℝ) - 2) - (((n : ℝ) - 2) + 1)) •
                  pairState a b) =
            SimpleGraph.prismSignlessAlphaPos n ((n : ℝ) - 2) •
              Sum.elim (pairState a b)
                ((SimpleGraph.prismSignlessAlphaPos n ((n : ℝ) - 2) - (((n : ℝ) - 2) + 1)) •
                  pairState a b) := by
        rw [graphMatrix_signless]
        simpa [Fintype.card_fin] using
          G.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaPos
            (pairState_dotProduct_ones a b) (pairState_top_signless_mulVec a b)
      have has_alphaNeg_eig (a b : Fin n) :
          graphMatrix G.complementaryPrism .signless *ᵥ
              Sum.elim (pairState a b)
                ((SimpleGraph.prismSignlessAlphaNeg n ((n : ℝ) - 2) - (((n : ℝ) - 2) + 1)) •
                  pairState a b) =
            SimpleGraph.prismSignlessAlphaNeg n ((n : ℝ) - 2) •
              Sum.elim (pairState a b)
                ((SimpleGraph.prismSignlessAlphaNeg n ((n : ℝ) - 2) - (((n : ℝ) - 2) + 1)) •
                  pairState a b) := by
        rw [graphMatrix_signless]
        simpa [Fintype.card_fin] using
          G.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessAlphaNeg
            (pairState_dotProduct_ones a b) (pairState_top_signless_mulVec a b)
      have opp_case : ∀ a b' : Fin n,
          ¬ HasRealPST (graphMatrix G.complementaryPrism .signless)
            (pairState (.inl a) (.inr b')) (pairState z w) := fun a b' hp ↦ by
        obtain ⟨d, hda⟩ := exists_fin_ne (by omega : 2 ≤ n) a
        have hreg := top_isRegularOfDegree (n := n)
        have hαPos := mem_activeEigenvalues_pairState_inl_inr .signless hda.symm b'
          (signless_alphaPos_coeff_irr hgt) (has_alphaPos_eig a d)
        have hαNeg := mem_activeEigenvalues_pairState_inl_inr .signless hda.symm b'
          (signless_alphaNeg_coeff_irr hgt) (has_alphaNeg_eig a d)
        have mem_beta : ∀ {r : ℝ},
            (r = SimpleGraph.prismSignlessBetaPos n (n - 1) ∨
              r = SimpleGraph.prismSignlessBetaNeg n (n - 1)) →
            (graphMatrix G.complementaryPrism .signless *ᵥ
              Sum.elim (1 : Fin n → ℝ) ((r - 2 * ((n - 1 : ℕ) : ℝ) - 1) • (1 : Fin n → ℝ)) =
              r • Sum.elim (1 : Fin n → ℝ)
                ((r - 2 * ((n - 1 : ℕ) : ℝ) - 1) • (1 : Fin n → ℝ))) →
            r ∈ hM.activeEigenvalues (WithLp.toLp 2 (pairState (.inl a) (.inr b'))) := by
          intro r hr heig
          refine (mem_activeEigenvalues_iff_exists_eigenvector hM _ r).mpr ⟨_, heig, ?_⟩
          rw [pairState_dotProduct]
          simp only [Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one]
          have hne1 := signless_beta_coeff_ne_one hgt r hr
          exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hne1.symm)
        have hβPos := mem_beta (Or.inl rfl) (by
          rw [graphMatrix_signless]; simpa [Fintype.card_fin] using
            hreg.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessBetaPos)
        have hβNeg := mem_beta (Or.inr rfl) (by
          rw [graphMatrix_signless]; simpa [Fintype.card_fin] using
            hreg.signlessLapMatrix_complementaryPrism_mulVec_prismSignlessBetaNeg)
        have hm : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        have hdiff : SimpleGraph.prismSignlessAlphaPos n ((n : ℝ) - 2) -
            SimpleGraph.prismSignlessAlphaNeg n ((n : ℝ) - 2) =
            Real.sqrt (((n - 2) ^ 2 + 4 : ℕ) : ℝ) := by
          rw [SimpleGraph.prismSignlessAlphaPos_def, SimpleGraph.prismSignlessAlphaNeg_def]
          have hrad : ((n : ℝ) - 2 * (((n : ℝ) - 2) + 1)) ^ 2 + 4 =
              (((n - 2) ^ 2 + 4 : ℕ) : ℝ) := by
            push_cast; rw [hm]; ring
          rw [hrad]; ring
        have hsum : (SimpleGraph.prismSignlessBetaPos n (n - 1) -
            SimpleGraph.prismSignlessAlphaPos n ((n : ℝ) - 2)) +
            (SimpleGraph.prismSignlessBetaNeg n (n - 1) -
              SimpleGraph.prismSignlessAlphaNeg n ((n : ℝ) - 2)) = ((n : ℤ) : ℝ) := by
          rw [SimpleGraph.prismSignlessBetaPos_def, SimpleGraph.prismSignlessBetaNeg_def,
            SimpleGraph.prismSignlessAlphaPos_def, SimpleGraph.prismSignlessAlphaNeg_def]
          push_cast; ring
        exact not_isPeriodicReal_of_alpha_beta hM (isRealPureState_pairState Sum.inl_ne_inr).ne_zero
          (SimpleGraph.prismSignlessAlphaNeg_lt_prismSignlessAlphaPos n ((n : ℝ) - 2))
          hαPos hαNeg hβPos hβNeg (not_isSquare_add_four_of_pos (by omega : 1 ≤ n - 2)) hdiff
          (by omega : (n : ℤ) ≠ 0) hsum (hp.isPeriodicReal hM)
      rcases x with a | a <;> rcases y with b | b
      · exact (hasRealPST_pairState_elim_of_sameCopy_irr .signless
          (fun h ↦ hxy (congrArg Sum.inl h)) (signless_alphaPos_coeff_irr hgt)
          (has_alphaPos_eig a b) hzw).1 hreal
      · exact opp_case a b hreal
      · exact opp_case b a (hasRealPST_pairState_swap_left hreal)
      · exact (hasRealPST_pairState_elim_of_sameCopy_irr .signless
          (fun h ↦ hxy (congrArg Sum.inr h)) (signless_alphaPos_coeff_irr hgt)
          (has_alphaPos_eig a b) hzw).2 hreal
  · rintro rfl
    refine (hasPairPST_def _ _).mpr
      ⟨.inl 0, .inl 1, .inr 0, .inr 1, by decide, by decide,
        (hasRealPST_def _ _ _).mpr ⟨Real.pi / 2, ?_⟩⟩
    have h01 : pairState (.inl 0 : Fin 2 ⊕ Fin 2) (.inl 1) =
        Sum.elim (pairState (0 : Fin 2) 1) (0 : Fin 2 → ℝ) := by
      ext (v | v) <;> simp [pairState_apply]
    have h01' : pairState (.inr 0 : Fin 2 ⊕ Fin 2) (.inr 1) =
        Sum.elim (0 : Fin 2 → ℝ) (pairState (0 : Fin 2) 1) := by
      ext (v | v) <;> simp [pairState_apply]
    rw [h01, h01']
    exact top_fin_two_complementaryPrism_pairPSTAt_signless

end SignlessLaplacianPST

end Papers.arxiv_2609_12725
