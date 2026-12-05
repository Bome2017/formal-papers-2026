module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wilton Kim, Van Long Phuoc Pham, Stanislav Kruglik, Han Mao Kiah,
"Big Secrets Small Shares: Revisiting Secure Multi-Party Computation",
arXiv:2610.27609 (v1), https://arxiv.org/abs/2610.27609.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2610_27609.PreprocessingPrivacy

/-!
# Two-Phase Dealer and Online Coupling Bijection (Section V.A, Eqs. 10–12)

This module constructs the explicit two-phase coupling bijection `fullSimulatorRandomnessEquiv` on
`FullProtocolTape F e d n b ℓ_I C` that relates simulated randomness (under dummy honest inputs)
to real randomness (under actual inputs).

In each preprocessing batch $r \in [b]$, the coupling selects $m$ honest dealers
`honestDealers T hTm : Fin m → Fin n` disjoint from the corrupted coalition $T$ ($|T| + m \le n$),
inverts the $m \times m$ Vandermonde submatrix `preprocSubmatrix α ι` on the bounded joint
evaluation kernel $\mathcal{K}_{T, d}^m$, and shifts only those $m$ honest dealers so that every
Vandermonde-extracted matched pair translates by the exact Eq. (12) kernel shift
`preprocSlotShift`. Simultaneously, `coupleOnlineTape` shifts honest input noises by
$L_T^{\mathrm{noise}}(x_i - x'_i)$ while leaving corrupted dealers, preprocessing messages to $T$,
corrupted input noises, and all $P_{\mathsf{king}}$ resharing noises unchanged.
-/

namespace Papers.arxiv_2610_27609

open scoped Polynomial

public section

section TwoPhaseCoupling
variable {B : Type*} [Field B]

/-- Explicit selection of $m$ distinct honest dealers in $[n] \setminus T$ whenever
$|T| + m \le n$ (Section V.A, line 352). -/
noncomputable def honestDealers {n m : ℕ} (T : Finset (Fin n)) (hTm : T.card + m ≤ n) :
    Fin m → Fin n :=
  fun l ↦
    ((Finset.univ \ T).orderEmbOfFin
      (by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]))
      ⟨l.1, by omega⟩

theorem honestDealers_injective {n m : ℕ} (T : Finset (Fin n)) (hTm : T.card + m ≤ n) :
    Function.Injective (honestDealers T hTm) := by
  intro l₁ l₂ h
  have hfin := ((Finset.univ \ T).orderEmbOfFin
    (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin])).injective h
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

theorem honestDealers_not_mem {n m : ℕ} (T : Finset (Fin n)) (hTm : T.card + m ≤ n)
    (l : Fin m) : honestDealers T hTm l ∉ T := by
  have hmem := (Finset.univ \ T).orderEmbOfFin_mem
    (by rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin])
    ⟨l.1, by omega⟩
  exact (Finset.mem_sdiff.mp hmem).2

/-- The polynomial difference $p' - p = -\sum_{j \in S} \tilde{s}_j(X)\, L_T(a_j - a'_j)(X)$
between simulated and real unmasked affine polynomials (Section V.A, line 365). -/
noncomputable def affineDiffPoly {n ℓ_I C ℓ_O k : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (hk : k ≤ C)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (S : Finset (Fin (ℓ_I + k)))
    (sCoeff : Fin (ℓ_I + k) → AdjoinRoot F) : Polynomial B :=
  - ∑ j ∈ S, polyRep F (sCoeff j) *
      canonicalLift F e T hα_inj hα_ne
        (ckt.evalWire realIn ⟨j.1, by omega⟩ - ckt.evalWire simIn ⟨j.1, by omega⟩)

lemma affineDiffPoly_swap {n ℓ_I C ℓ_O k : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (hk : k ≤ C)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (S : Finset (Fin (ℓ_I + k)))
    (sCoeff : Fin (ℓ_I + k) → AdjoinRoot F) :
    affineDiffPoly F e T hα_inj hα_ne ckt hk simIn realIn S sCoeff =
      - affineDiffPoly F e T hα_inj hα_ne ckt hk realIn simIn S sCoeff := by
  rw [affineDiffPoly, affineDiffPoly, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsub : ckt.evalWire simIn ⟨j.1, by omega⟩ - ckt.evalWire realIn ⟨j.1, by omega⟩ =
      -(ckt.evalWire realIn ⟨j.1, by omega⟩ - ckt.evalWire simIn ⟨j.1, by omega⟩) := by ring
  rw [hsub, canonicalLift_neg, mul_neg, neg_neg]

theorem affineDiffPoly_mem_degreeLT {n ℓ_I C ℓ_O k : ℕ} {F : Polynomial B} {e d : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    {T : Finset (Fin n)} (hT : T.card ≤ d - (2 * e - 1) + 1)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (hk : k ≤ C)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (S : Finset (Fin (ℓ_I + k)))
    (sCoeff : Fin (ℓ_I + k) → AdjoinRoot F) :
    affineDiffPoly F e T hα_inj hα_ne ckt hk realIn simIn S sCoeff ∈
      Polynomial.degreeLT B (2 * d + 1) := by
  rw [affineDiffPoly]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
  rw [canonicalLift_def]
  exact Polynomial.degreeLT_mono (by omega : d + e ≤ 2 * d + 1)
    (polyRep_mul_atomicPoly_mem_degreeLT hF hF_deg he hd (sCoeff j) _
      (canonicalLiftNoise_mem_degreeLT F hT hα_inj hα_ne _))

theorem evalOnCoalition_affineDiffPoly {n ℓ_I C ℓ_O k : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (hk : k ≤ C)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (S : Finset (Fin (ℓ_I + k)))
    (sCoeff : Fin (ℓ_I + k) → AdjoinRoot F) :
    evalOnCoalition α T (affineDiffPoly F e T hα_inj hα_ne ckt hk realIn simIn S sCoeff) = 0 := by
  ext i
  rw [evalOnCoalition_apply, Pi.zero_apply, affineDiffPoly, Polynomial.eval_neg]
  change -(Polynomial.evalRingHom (α i.1) (∑ j ∈ S, _)) = 0
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    eval_canonicalLift_of_mem F e T hα_inj hα_ne _ i.2, mul_zero, Finset.sum_const_zero, neg_zero]

theorem decodePoly_affineDiffPoly {n ℓ_I C ℓ_O k : ℕ} {F : Polynomial B} {e : ℕ}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (hk : k ≤ C)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (s : AdjoinRoot F) (S : Finset (Fin (ℓ_I + k)))
    (sCoeff : Fin (ℓ_I + k) → AdjoinRoot F) :
    decodePoly F e (affineDiffPoly F e T hα_inj hα_ne ckt hk realIn simIn S sCoeff) =
      evalAffineComb s S sCoeff (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩) -
        evalAffineComb s S sCoeff (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩) := by
  rw [affineDiffPoly, decodePoly_neg]
  have hsum :
      decodePoly F e (∑ j ∈ S, polyRep F (sCoeff j) *
        canonicalLift F e T hα_inj hα_ne
          (ckt.evalWire realIn ⟨j.1, by omega⟩ - ckt.evalWire simIn ⟨j.1, by omega⟩)) =
      ∑ j ∈ S, decodePoly F e (polyRep F (sCoeff j) *
        canonicalLift F e T hα_inj hα_ne
          (ckt.evalWire realIn ⟨j.1, by omega⟩ - ckt.evalWire simIn ⟨j.1, by omega⟩)) := by
    simpa only [decodePolyLinearMap_apply] using
      map_sum (decodePolyLinearMap F e)
        (fun j ↦ polyRep F (sCoeff j) *
          canonicalLift F e T hα_inj hα_ne
            (ckt.evalWire realIn ⟨j.1, by omega⟩ - ckt.evalWire simIn ⟨j.1, by omega⟩)) S
  rw [hsum]
  have hterm : ∀ j ∈ S,
      decodePoly F e (polyRep F (sCoeff j) *
        canonicalLift F e T hα_inj hα_ne
          (ckt.evalWire realIn ⟨j.1, by omega⟩ - ckt.evalWire simIn ⟨j.1, by omega⟩)) =
        sCoeff j * (ckt.evalWire realIn ⟨j.1, by omega⟩ - ckt.evalWire simIn ⟨j.1, by omega⟩) := by
    intro j _
    rw [canonicalLift_def, decodePoly_polyRep_mul_atomicPoly hF hF_deg he]
  rw [Finset.sum_congr rfl hterm, evalAffineComb_def, evalAffineComb_def]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

theorem affineDiffPoly_eq_sub_unmaskedAffinePoly {n ℓ_I C ℓ_O k : ℕ} (F : Polynomial B) (e : ℕ)
    (T : Finset (Fin n)) {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (hk : k ≤ C)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (s : AdjoinRoot F) (S : Finset (Fin (ℓ_I + k)))
    (sCoeff : Fin (ℓ_I + k) → AdjoinRoot F)
    (fReal fSim : Fin (ℓ_I + k) → Polynomial B)
    (hWI : ∀ j ∈ S, WireInvariant F e T hα_inj hα_ne (fReal j) (fSim j)
      (ckt.evalWire realIn ⟨j.1, by omega⟩) (ckt.evalWire simIn ⟨j.1, by omega⟩)) :
    unmaskedAffinePoly F s S sCoeff fSim - unmaskedAffinePoly F s S sCoeff fReal =
      affineDiffPoly F e T hα_inj hα_ne ckt hk realIn simIn S sCoeff := by
  rw [unmaskedAffinePoly_def, unmaskedAffinePoly_def, affineDiffPoly]
  have hsub :
      (polyRep F s + ∑ j ∈ S, polyRep F (sCoeff j) * fSim j) -
        (polyRep F s + ∑ j ∈ S, polyRep F (sCoeff j) * fReal j) =
      - ∑ j ∈ S, polyRep F (sCoeff j) * (fReal j - fSim j) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsub]; congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [(wireInvariant_def F e T hα_inj hα_ne _ _ _ _).mp (hWI j hj)]

/-- Helper: extract the linear-index `idx`-th preprocessed matched pair tape from `preproc`. -/
noncomputable def preprocSlotTape {n e d b m : ℕ} (F : Polynomial B) (α : Fin n → B)
    (hm : 0 < m) (preproc : PreprocTape F e d n b) (idx : ℕ) (hidx : idx < b * m) :
    ValidMatchedPairTape F e d :=
  extractValidMatchedPairTape F m α
    (preproc ⟨idx / m, (Nat.div_lt_iff_lt_mul hm).2 hidx⟩)
    ⟨idx % m, Nat.mod_lt idx hm⟩

lemma preprocSlotTape_def {n e d b m : ℕ} (F : Polynomial B) (α : Fin n → B)
    (hm : 0 < m) (preproc : PreprocTape F e d n b) (idx : ℕ) (hidx : idx < b * m) :
    preprocSlotTape F α hm preproc idx hidx =
      extractValidMatchedPairTape F m α
        (preproc ⟨idx / m, (Nat.div_lt_iff_lt_mul hm).2 hidx⟩)
        ⟨idx % m, Nat.mod_lt idx hm⟩ := by rfl

/-- Auxiliary index-based version of `preprocSlotShift` parameterized directly by the linear slot
index `idx : ℕ`. -/
noncomputable def preprocSlotShiftOfIdx {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (T : Finset (Fin n)) {α : Fin n → B}
    (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (hm : 0 < m)
    (hcap : 3 * C ≤ b * m) (realIn simIn : Fin ℓ_I → AdjoinRoot F)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C)
    (idx : ℕ) : Polynomial B × Polynomial B :=
  if hidx : idx < 3 * C then
    let g : Fin C := ⟨idx / 3, by omega⟩
    let gate := ckt.gate g
    if idx % 3 = 0 then
      couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          gate.S gate.sCoeff) 0
    else if idx % 3 = 1 then
      couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          gate.R gate.tCoeff) 0
    else
      let p₁ := preprocSlotTape F α hm preproc (3 * g.1) (lt_of_lt_of_le (by omega) hcap)
      let p₂ := preprocSlotTape F α hm preproc (3 * g.1 + 1) (lt_of_lt_of_le (by omega) hcap)
      let aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
      let aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
      let bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
      let bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
      let fASim := atomicPoly F e aSim ((online.2 g).1.1 - p₁.2.1.1)
      let fBSim := atomicPoly F e bSim ((online.2 g).2.1.1 - p₂.2.1.1)
      let fAReal := fASim + canonicalLift F e T hα_inj hα_ne (aReal - aSim)
      let fBReal := fBSim + canonicalLift F e T hα_inj hα_ne (bReal - bSim)
      couplingShiftPolyPair F e T hα_inj hα_ne (fASim * fBSim) (fAReal * fBReal)
  else
    0

/-- The bounded-kernel shift polynomial pair $\Delta(r, k) \in \mathcal{K}_{T, d}$ to apply at
preprocessing slot $(r, k)$ (linear index $\mathrm{idx} = r m + k$) when coupling simulated
randomness to real randomness (Section V.A, Eq. 12). -/
noncomputable def preprocSlotShift {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (T : Finset (Fin n)) {α : Fin n → B}
    (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (hm : 0 < m)
    (hcap : 3 * C ≤ b * m) (realIn simIn : Fin ℓ_I → AdjoinRoot F)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C)
    (r : Fin b) (k : Fin m) : Polynomial B × Polynomial B :=
  preprocSlotShiftOfIdx ckt T hα_inj hα_ne hm hcap realIn simIn preproc online (r.1 * m + k.1)

lemma preprocSlotShift_eq_slot0 {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (T : Finset (Fin n)) {α : Fin n → B}
    (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (hm : 0 < m)
    (hcap : 3 * C ≤ b * m) (realIn simIn : Fin ℓ_I → AdjoinRoot F)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online
      ⟨(3 * g.1) / m, (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_le (by omega) hcap)⟩
      ⟨(3 * g.1) % m, Nat.mod_lt _ hm⟩ =
      couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          (ckt.gate g).S (ckt.gate g).sCoeff) 0 := by
  rw [preprocSlotShift]
  have hidx : (3 * g.1) / m * m + (3 * g.1) % m = 3 * g.1 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  change preprocSlotShiftOfIdx ckt T hα_inj hα_ne hm hcap realIn simIn preproc online
    ((3 * g.1) / m * m + (3 * g.1) % m) = _
  rw [hidx, preprocSlotShiftOfIdx]
  simp only [show 3 * g.1 < 3 * C by omega, ↓reduceDIte,
    show (3 * g.1) % 3 = 0 by omega, ↓reduceIte]
  have hgen : ∀ g' : Fin C, g' = g →
      couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g'.2) realIn simIn
          (ckt.gate g').S (ckt.gate g').sCoeff) 0 =
      couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          (ckt.gate g).S (ckt.gate g).sCoeff) 0 := by
    rintro _ rfl; rfl
  exact hgen _ (Fin.ext (by dsimp; omega))

lemma preprocSlotShift_eq_slot1 {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (T : Finset (Fin n)) {α : Fin n → B}
    (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (hm : 0 < m)
    (hcap : 3 * C ≤ b * m) (realIn simIn : Fin ℓ_I → AdjoinRoot F)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online
      ⟨(3 * g.1 + 1) / m, (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_le (by omega) hcap)⟩
      ⟨(3 * g.1 + 1) % m, Nat.mod_lt _ hm⟩ =
      couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          (ckt.gate g).R (ckt.gate g).tCoeff) 0 := by
  rw [preprocSlotShift]
  have hidx : (3 * g.1 + 1) / m * m + (3 * g.1 + 1) % m = 3 * g.1 + 1 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  change preprocSlotShiftOfIdx ckt T hα_inj hα_ne hm hcap realIn simIn preproc online
    ((3 * g.1 + 1) / m * m + (3 * g.1 + 1) % m) = _
  rw [hidx, preprocSlotShiftOfIdx]
  simp only [show 3 * g.1 + 1 < 3 * C by omega, ↓reduceDIte,
    show (3 * g.1 + 1) % 3 = 1 by omega, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte]
  have hgen : ∀ g' : Fin C, g' = g →
      couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g'.2) realIn simIn
          (ckt.gate g').R (ckt.gate g').tCoeff) 0 =
      couplingShiftPolyPair F e T hα_inj hα_ne
        (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
          (ckt.gate g).R (ckt.gate g).tCoeff) 0 := by
    rintro _ rfl; rfl
  exact hgen _ (Fin.ext (by dsimp; omega))

lemma preprocSlotShift_eq_slot2 {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) (T : Finset (Fin n)) {α : Fin n → B}
    (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (hm : 0 < m)
    (hcap : 3 * C ≤ b * m) (realIn simIn : Fin ℓ_I → AdjoinRoot F)
    (preproc : PreprocTape F e d n b) (online : OnlineTape B e d ℓ_I C) (g : Fin C) :
    let gate := ckt.gate g
    let p₁ := preprocSlotTape F α hm preproc (3 * g.1) (lt_of_lt_of_le (by omega) hcap)
    let p₂ := preprocSlotTape F α hm preproc (3 * g.1 + 1) (lt_of_lt_of_le (by omega) hcap)
    let aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
    let aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
    let bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
    let bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
    let fASim := atomicPoly F e aSim ((online.2 g).1.1 - p₁.2.1.1)
    let fBSim := atomicPoly F e bSim ((online.2 g).2.1.1 - p₂.2.1.1)
    let fAReal := fASim + canonicalLift F e T hα_inj hα_ne (aReal - aSim)
    let fBReal := fBSim + canonicalLift F e T hα_inj hα_ne (bReal - bSim)
    preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online
      ⟨(3 * g.1 + 2) / m, (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_le (by omega) hcap)⟩
      ⟨(3 * g.1 + 2) % m, Nat.mod_lt _ hm⟩ =
      couplingShiftPolyPair F e T hα_inj hα_ne (fASim * fBSim) (fAReal * fBReal) := by
  dsimp only
  rw [preprocSlotShift]
  have hidx : (3 * g.1 + 2) / m * m + (3 * g.1 + 2) % m = 3 * g.1 + 2 := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  change preprocSlotShiftOfIdx ckt T hα_inj hα_ne hm hcap realIn simIn preproc online
    ((3 * g.1 + 2) / m * m + (3 * g.1 + 2) % m) = _
  rw [hidx, preprocSlotShiftOfIdx]
  simp only [show 3 * g.1 + 2 < 3 * C by omega, ↓reduceDIte,
    show (3 * g.1 + 2) % 3 = 2 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (2 : ℕ) ≠ 1 by omega, ↓reduceIte]
  have hgen : ∀ g' : Fin C, g' = g →
      let gate := ckt.gate g'
      let p₁ := preprocSlotTape F α hm preproc (3 * g'.1) (lt_of_lt_of_le (by omega) hcap)
      let p₂ := preprocSlotTape F α hm preproc (3 * g'.1 + 1) (lt_of_lt_of_le (by omega) hcap)
      let aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
      let aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
      let bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
      let bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
      let fASim := atomicPoly F e aSim ((online.2 g').1.1 - p₁.2.1.1)
      let fBSim := atomicPoly F e bSim ((online.2 g').2.1.1 - p₂.2.1.1)
      let fAReal := fASim + canonicalLift F e T hα_inj hα_ne (aReal - aSim)
      let fBReal := fBSim + canonicalLift F e T hα_inj hα_ne (bReal - bSim)
      couplingShiftPolyPair F e T hα_inj hα_ne (fASim * fBSim) (fAReal * fBReal) =
      let gate := ckt.gate g
      let p₁ := preprocSlotTape F α hm preproc (3 * g.1) (lt_of_lt_of_le (by omega) hcap)
      let p₂ := preprocSlotTape F α hm preproc (3 * g.1 + 1) (lt_of_lt_of_le (by omega) hcap)
      let aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
      let aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
      let bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
      let bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
      let fASim := atomicPoly F e aSim ((online.2 g).1.1 - p₁.2.1.1)
      let fBSim := atomicPoly F e bSim ((online.2 g).2.1.1 - p₂.2.1.1)
      let fAReal := fASim + canonicalLift F e T hα_inj hα_ne (aReal - aSim)
      let fBReal := fBSim + canonicalLift F e T hα_inj hα_ne (bReal - bSim)
      couplingShiftPolyPair F e T hα_inj hα_ne (fASim * fBSim) (fAReal * fBReal) := by
    rintro _ rfl; rfl
  exact hgen _ (Fin.ext (by dsimp; omega))

/-- Helper: product of two degree-$< d+1$ polynomials has degree $< 2d + 1$. -/
lemma mul_mem_degreeLT_two_mul_add_one {d : ℕ} {p q : Polynomial B}
    (hp : p ∈ Polynomial.degreeLT B (d + 1)) (hq : q ∈ Polynomial.degreeLT B (d + 1)) :
    p * q ∈ Polynomial.degreeLT B (2 * d + 1) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  rw [Polynomial.mem_degreeLT] at hp hq ⊢
  rw [Polynomial.degree_eq_natDegree hp0] at hp
  rw [Polynomial.degree_eq_natDegree hq0] at hq
  have hp' : p.natDegree < d + 1 := by exact_mod_cast hp
  have hq' : q.natDegree < d + 1 := by exact_mod_cast hq
  refine (Polynomial.degree_mul_le p q).trans_lt ?_
  rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hq0]
  have hsum : (p.natDegree : WithBot ℕ) + (q.natDegree : WithBot ℕ) =
      ((p.natDegree + q.natDegree : ℕ) : WithBot ℕ) := by exact_mod_cast rfl
  rw [hsum]
  exact_mod_cast (by omega : p.natDegree + q.natDegree < 2 * d + 1)

/-- Every slot shift $\Delta(r, k)$ lies in `boundedJointEvalKernel F e d α T`. -/
theorem preprocSlotShift_mem_boundedKernel {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) {α : Fin n → B} (hα_inj : Function.Injective α)
    (hα_ne : ∀ i, α i ≠ 0) (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (preproc : PreprocTape F e d n b)
    (online : OnlineTape B e d ℓ_I C) (r : Fin b) (k : Fin m) :
    preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online r k ∈
      boundedJointEvalKernel F e d α T := by
  rw [preprocSlotShift, preprocSlotShiftOfIdx]; dsimp only
  by_cases hidx : r.1 * m + k.1 < 3 * C
  · simp only [hidx, ↓reduceDIte]
    by_cases hmod0 : (r.1 * m + k.1) % 3 = 0
    · simp only [hmod0, ↓reduceIte]
      exact couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne
        (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn _ _)
        (Submodule.zero_mem _)
        (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero])
    · simp only [hmod0, ↓reduceIte]
      by_cases hmod1 : (r.1 * m + k.1) % 3 = 1
      · simp only [hmod1, ↓reduceIte]
        exact couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne
          (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn _ _)
          (Submodule.zero_mem _)
          (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero])
      · simp only [hmod1, ↓reduceIte]
        set g : Fin C := ⟨(r.1 * m + k.1) / 3, by omega⟩
        set gate := ckt.gate g
        set p₁ := preprocSlotTape F α hm preproc (3 * g.1) (lt_of_lt_of_le (by omega) hcap)
        set p₂ := preprocSlotTape F α hm preproc (3 * g.1 + 1) (lt_of_lt_of_le (by omega) hcap)
        set aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
        set aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
        set bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
        set bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
        have hfA_sim : atomicPoly F e aSim ((online.2 g).1.1 - p₁.2.1.1) ∈
            Polynomial.degreeLT B (d + 1) :=
          atomicPoly_mem_degreeLT hF hF_deg hd _ (Submodule.sub_mem _ (online.2 g).1.2 p₁.2.1.2)
        have hfB_sim : atomicPoly F e bSim ((online.2 g).2.1.1 - p₂.2.1.1) ∈
            Polynomial.degreeLT B (d + 1) :=
          atomicPoly_mem_degreeLT hF hF_deg hd _ (Submodule.sub_mem _ (online.2 g).2.1.2 p₂.2.1.2)
        have hfA_real :
            atomicPoly F e aSim ((online.2 g).1.1 - p₁.2.1.1) +
              canonicalLift F e T hα_inj hα_ne (aReal - aSim) ∈ Polynomial.degreeLT B (d + 1) :=
          Submodule.add_mem _ hfA_sim (canonicalLift_mem_degreeLT hF hF_deg hd hT hα_inj hα_ne _)
        have hfB_real :
            atomicPoly F e bSim ((online.2 g).2.1.1 - p₂.2.1.1) +
              canonicalLift F e T hα_inj hα_ne (bReal - bSim) ∈ Polynomial.degreeLT B (d + 1) :=
          Submodule.add_mem _ hfB_sim (canonicalLift_mem_degreeLT hF hF_deg hd hT hα_inj hα_ne _)
        have hE_A : evalOnCoalition α T (atomicPoly F e aSim ((online.2 g).1.1 - p₁.2.1.1)) =
            evalOnCoalition α T (atomicPoly F e aSim ((online.2 g).1.1 - p₁.2.1.1) +
              canonicalLift F e T hα_inj hα_ne (aReal - aSim)) := by
          rw [evalOnCoalition_add, evalOnCoalition_canonicalLift, add_zero]
        have hE_B : evalOnCoalition α T (atomicPoly F e bSim ((online.2 g).2.1.1 - p₂.2.1.1)) =
            evalOnCoalition α T (atomicPoly F e bSim ((online.2 g).2.1.1 - p₂.2.1.1) +
              canonicalLift F e T hα_inj hα_ne (bReal - bSim)) := by
          rw [evalOnCoalition_add, evalOnCoalition_canonicalLift, add_zero]
        exact couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne
          (mul_mem_degreeLT_two_mul_add_one hfA_sim hfB_sim)
          (mul_mem_degreeLT_two_mul_add_one hfA_real hfB_real)
          (evalOnCoalition_mul_eq α T hE_A hE_B)
  · simp only [hidx, ↓reduceDIte]; exact Submodule.zero_mem _

/-- Honest-dealer kernel shift vector $M_\iota^{-1} \Delta_r \in \mathcal{K}_{T, d}^m$ for batch
`r : Fin b`, lifted back to `ValidMatchedPairTape F e d` via `matchedPolyEquiv.symm`. -/
noncomputable def batchHonestDealerShift {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (preproc : PreprocTape F e d n b)
    (online : OnlineTape B e d ℓ_I C) (r : Fin b) (l : Fin m) :
    ValidMatchedPairTape F e d :=
  let Δ : Fin m → boundedJointEvalKernel F e d α T := fun k ↦
    ⟨preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online r k,
     preprocSlotShift_mem_boundedKernel hF hF_deg he hd ckt hT hα_inj hα_ne hm hcap
       realIn simIn preproc online r k⟩
  let δ := (vandermondeBoundedKernelEquiv F e d hα_inj T (honestDealers_injective T hTm)).symm Δ l
  (matchedPolyEquiv hF hF_deg he hd).symm
    ⟨δ.1, ((mem_boundedJointEvalKernel_iff F e d α T _).mp δ.2).1⟩

/-- Coupled preprocessing tape: shifts ONLY the $m$ honest dealers `honestDealers T hTm l` in each
batch by `batchHonestDealerShift`, leaving all corrupted dealers and all coalition shares unchanged
while translating the Vandermonde-extracted pairs by `preprocSlotShift`. -/
noncomputable def couplePreprocTape {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (preproc : PreprocTape F e d n b)
    (online : OnlineTape B e d ℓ_I C) : PreprocTape F e d n b :=
  fun r i ↦
    preproc r i + ∑ l : Fin m,
      if honestDealers T hTm l = i then
        batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online r l
      else 0

/-- Corrupted dealers' preprocessing tapes are completely unchanged by `couplePreprocTape`. -/
theorem couplePreprocTape_of_mem {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (preproc : PreprocTape F e d n b)
    (online : OnlineTape B e d ℓ_I C) (r : Fin b) {i : Fin n} (hi : i ∈ T) :
    couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn preproc online r i = preproc r i := by
  rw [couplePreprocTape]
  have hzero : ∀ l : Fin m, honestDealers T hTm l ≠ i := fun l heq ↦
    honestDealers_not_mem T hTm l (heq ▸ hi)
  simp [hzero]

/-- All preprocessing share messages received by corrupted parties $j \in T$ from every dealer
$i \in [n]$ are unchanged by `couplePreprocTape` (every shift lies in $\mathcal{K}_{T, d}$). -/
theorem preprocRecvMsgs_couplePreprocTape {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (preproc : PreprocTape F e d n b)
    (online : OnlineTape B e d ℓ_I C) (r : Fin b) (i : Fin n) (j : T) :
    let t' := couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn preproc online r i
    let t := preproc r i
    (atomicShare F e α t'.1 t'.2.1.1 j.1,
     compactShare F e α t'.1 t'.2.2.1.1 t'.2.2.2.1 j.1) =
    (atomicShare F e α t.1 t.2.1.1 j.1,
     compactShare F e α t.1 t.2.2.1.1 t.2.2.2.1 j.1) := by
  dsimp only
  set eM := matchedPolyEquiv hF hF_deg he hd
  have hshift_eval : ∀ l : Fin m,
      let s := batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn preproc online r l
      (atomicPoly F e s.1 s.2.1.1).eval (α j.1) = 0 ∧
      (compactPoly F e s.1 s.2.2.1.1 s.2.2.2.1).eval (α j.1) = 0 := by
    intro l
    set Δ : Fin m → boundedJointEvalKernel F e d α T := fun k ↦
      ⟨preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online r k,
       preprocSlotShift_mem_boundedKernel hF hF_deg he hd ckt hT hα_inj hα_ne hm hcap
         realIn simIn preproc online r k⟩
    set δ := (vandermondeBoundedKernelEquiv F e d hα_inj T (honestDealers_injective T hTm)).symm Δ l
    set s := batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn preproc online r l
    have hval : (atomicPoly F e s.1 s.2.1.1, compactPoly F e s.1 s.2.2.1.1 s.2.2.2.1) = δ.1 := by
      have h := congrArg Subtype.val
        (eM.apply_symm_apply ⟨δ.1, ((mem_boundedJointEvalKernel_iff F e d α T _).mp δ.2).1⟩)
      rw [matchedPolyEquiv_val] at h
      exact h
    have hval1 : atomicPoly F e s.1 s.2.1.1 = δ.1.1 := congrArg Prod.fst hval
    have hval2 : compactPoly F e s.1 s.2.2.1.1 s.2.2.2.1 = δ.1.2 := congrArg Prod.snd hval
    have hker := (mem_jointEvalKernel_iff F e α T δ.1).mp
      ((mem_boundedJointEvalKernel_iff F e d α T δ.1).mp δ.2).2
    refine ⟨?_, ?_⟩
    · rw [hval1, ← evalOnCoalition_apply α T δ.1.1 j]; exact congr_fun hker.2.1 j
    · rw [hval2, ← evalOnCoalition_apply α T δ.1.2 j]; exact congr_fun hker.2.2 j
  set S : ValidMatchedPairTape F e d := ∑ l : Fin m,
    if honestDealers T hTm l = i then
      batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn preproc online r l
    else 0
  have hpair :
      (atomicPoly F e S.1 S.2.1.1, compactPoly F e S.1 S.2.2.1.1 S.2.2.2.1) =
      ∑ l : Fin m, (eM (if honestDealers T hTm l = i then
        batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online r l else 0)).1 := by
    rw [← matchedPolyEquiv_val hF hF_deg he hd, map_sum, Submodule.coe_sum]
  have hpair1 : atomicPoly F e S.1 S.2.1.1 =
      (∑ l : Fin m, (eM (if honestDealers T hTm l = i then
        batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online r l else 0)).1).1 := congrArg Prod.fst hpair
  have hpair2 : compactPoly F e S.1 S.2.2.1.1 S.2.2.2.1 =
      (∑ l : Fin m, (eM (if honestDealers T hTm l = i then
        batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online r l else 0)).1).2 := congrArg Prod.snd hpair
  have hsum_eval :
      (atomicPoly F e S.1 S.2.1.1).eval (α j.1) = 0 ∧
      (compactPoly F e S.1 S.2.2.1.1 S.2.2.2.1).eval (α j.1) = 0 := by
    refine ⟨?_, ?_⟩
    · rw [hpair1, Prod.fst_sum]
      change Polynomial.evalRingHom (α j.1) (∑ l : Fin m, _) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs
      · rw [Polynomial.coe_evalRingHom, matchedPolyEquiv_val]; exact (hshift_eval l).1
      · simp
    · rw [hpair2, Prod.snd_sum]
      change Polynomial.evalRingHom (α j.1) (∑ l : Fin m, _) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs
      · rw [Polynomial.coe_evalRingHom, matchedPolyEquiv_val]; exact (hshift_eval l).2
      · simp
  rw [couplePreprocTape]
  refine Prod.ext ?_ ?_
  · rw [atomicShare_def, atomicShare_def]
    change (atomicPoly F e ((preproc r i).1 + S.1) ((preproc r i).2.1.1 + S.2.1.1)).eval (α j.1) = _
    rw [atomicPoly_add, Polynomial.eval_add, hsum_eval.1, add_zero]
  · rw [compactShare_def, compactShare_def]
    change (compactPoly F e ((preproc r i).1 + S.1) ((preproc r i).2.2.1.1 + S.2.2.1.1)
      ((preproc r i).2.2.2.1 + S.2.2.2.1)).eval (α j.1) = _
    rw [compactPoly_add, Polynomial.eval_add, hsum_eval.2, add_zero]

/-- Vandermonde extraction of `couplePreprocTape` shifts slot `(r, k)` by the exact inverse
image under `matchedPolyEquiv` of `preprocSlotShift`. -/
theorem extract_couplePreprocTape {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (preproc : PreprocTape F e d n b)
    (online : OnlineTape B e d ℓ_I C) (r : Fin b) (k : Fin m) :
    extractValidMatchedPairTape F m α
      (couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn preproc online r) k =
      extractValidMatchedPairTape F m α (preproc r) k +
        (matchedPolyEquiv hF hF_deg he hd).symm
          ⟨preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online r k,
           ((mem_boundedJointEvalKernel_iff F e d α T _).mp
             (preprocSlotShift_mem_boundedKernel hF hF_deg he hd ckt hT hα_inj hα_ne hm hcap
               realIn simIn preproc online r k)).1⟩ := by
  set eM := matchedPolyEquiv hF hF_deg he hd
  apply eM.injective
  rw [extractValidMatchedPairTape_eq_sum, extractValidMatchedPairTape_eq_sum, map_add,
    eM.apply_symm_apply]
  have hlin :
      ∑ i : Fin n, preprocMatrix m α k i •
        couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online r i =
      (∑ i : Fin n, preprocMatrix m α k i • preproc r i) +
      ∑ l : Fin m, preprocSubmatrix α (honestDealers T hTm) k l •
        batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online r l := by
    simp_rw [couplePreprocTape, smul_add, Finset.sum_add_distrib]
    congr 1
    simp_rw [Finset.smul_sum, smul_ite, smul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ (honestDealers T hTm l)]
    simp [preprocSubmatrix_apply]
  rw [hlin, map_add]; congr 1
  apply Subtype.ext
  rw [map_sum, Submodule.coe_sum]
  set Δ : Fin m → boundedJointEvalKernel F e d α T := fun k' ↦
    ⟨preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online r k',
     preprocSlotShift_mem_boundedKernel hF hF_deg he hd ckt hT hα_inj hα_ne hm hcap
       realIn simIn preproc online r k'⟩
  set eV := vandermondeBoundedKernelEquiv F e d hα_inj T (honestDealers_injective T hTm)
  have hV := congrArg (fun v ↦ (v k).1) (eV.apply_symm_apply Δ)
  rw [vandermondeBoundedKernelEquiv_apply, Submodule.coe_sum] at hV
  rw [← hV]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, SetLike.val_smul, SetLike.val_smul]
  congr 1
  exact congrArg Subtype.val
    (eM.apply_symm_apply ⟨(eV.symm Δ l).1,
      ((mem_boundedJointEvalKernel_iff F e d α T _).mp (eV.symm Δ l).2).1⟩)

lemma couplingShiftPolyPair_swap {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (p p' : Polynomial B) :
    couplingShiftPolyPair F e T hα_inj hα_ne p' p =
      - couplingShiftPolyPair F e T hα_inj hα_ne p p' := by
  rw [couplingShiftPolyPair_def, couplingShiftPolyPair_def]
  apply Prod.ext
  · rw [Prod.fst_neg]
    dsimp only
    rw [show p' - p = -(p - p') by ring, decodePoly_neg, canonicalLift_neg]
  · rw [Prod.snd_neg]; dsimp only; ring

lemma couplingShiftPolyPair_neg_zero {n : ℕ} (F : Polynomial B) (e : ℕ) (T : Finset (Fin n))
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0) (p : Polynomial B) :
    couplingShiftPolyPair F e T hα_inj hα_ne (-p) 0 =
      - couplingShiftPolyPair F e T hα_inj hα_ne p 0 := by
  rw [couplingShiftPolyPair_def, couplingShiftPolyPair_def]
  apply Prod.ext
  · rw [Prod.fst_neg]
    dsimp only
    rw [sub_zero, sub_zero, decodePoly_neg, canonicalLift_neg]
  · rw [Prod.snd_neg]; dsimp only; ring

/-- Applying `preprocSlotShift` with `(simIn, realIn)` on the coupled preprocessing tape gives the
exact negation of `preprocSlotShift` with `(realIn, simIn)` on the original tape. -/
theorem preprocSlotShift_coupled_swap {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (preproc : PreprocTape F e d n b)
    (online : OnlineTape B e d ℓ_I C) (r : Fin b) (k : Fin m) :
    preprocSlotShift ckt T hα_inj hα_ne hm hcap simIn realIn
        (couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online) online r k =
      - preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online r k := by
  rw [preprocSlotShift, preprocSlotShiftOfIdx, preprocSlotShift, preprocSlotShiftOfIdx]; dsimp only
  by_cases hidx : r.1 * m + k.1 < 3 * C
  · simp only [hidx, ↓reduceDIte]
    by_cases hmod0 : (r.1 * m + k.1) % 3 = 0
    · simp only [hmod0, ↓reduceIte]
      rw [affineDiffPoly_swap, couplingShiftPolyPair_neg_zero]
    · simp only [hmod0, ↓reduceIte]
      by_cases hmod1 : (r.1 * m + k.1) % 3 = 1
      · simp only [hmod1, ↓reduceIte]
        rw [affineDiffPoly_swap, couplingShiftPolyPair_neg_zero]
      · simp only [hmod1, ↓reduceIte]
        set g : Fin C := ⟨(r.1 * m + k.1) / 3, by omega⟩
        set gate := ckt.gate g
        set preproc' := couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online
        set aReal := gate.evalLeft (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
        set aSim := gate.evalLeft (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
        set bReal := gate.evalRight (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩)
        set bSim := gate.evalRight (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩)
        have hcongr : ∀ {x y : matchedPolySubmodule F e d}, x.1 = y.1 →
            (matchedPolyEquiv hF hF_deg he hd).symm x =
            (matchedPolyEquiv hF hF_deg he hd).symm y :=
          fun h ↦ congrArg _ (Subtype.ext h)
        have hslot1 :
            (preprocSlotTape F α hm preproc' (3 * g.1) (lt_of_lt_of_le (by omega) hcap)).toPair =
            matchedSharingPairCoupling F e T hα_inj hα_ne
              (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
                gate.S gate.sCoeff) 0
              (preprocSlotTape F α hm preproc (3 * g.1)
                (lt_of_lt_of_le (by omega) hcap)).toPair := by
          rw [preprocSlotTape_def, preprocSlotTape_def, extract_couplePreprocTape]
          have hsh := preprocSlotShift_eq_slot0 ckt T hα_inj hα_ne hm hcap realIn simIn
            preproc online g
          rw [hcongr (y := ⟨couplingShiftPolyPair F e T hα_inj hα_ne
              (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
                gate.S gate.sCoeff) 0,
            ((mem_boundedJointEvalKernel_iff F e d α T _).mp
              (couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne
                (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn
                  gate.S gate.sCoeff)
                (Submodule.zero_mem _)
                (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero]))).1⟩) hsh]
          exact toPair_add_couplingShift hF hF_deg he hd hT hα_inj hα_ne
            (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn
              gate.S gate.sCoeff)
            (Submodule.zero_mem _)
            (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero]) _
        have hslot2 :
            (preprocSlotTape F α hm preproc' (3 * g.1 + 1)
              (lt_of_lt_of_le (by omega) hcap)).toPair =
            matchedSharingPairCoupling F e T hα_inj hα_ne
              (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
                gate.R gate.tCoeff) 0
              (preprocSlotTape F α hm preproc (3 * g.1 + 1)
                (lt_of_lt_of_le (by omega) hcap)).toPair := by
          rw [preprocSlotTape_def, preprocSlotTape_def, extract_couplePreprocTape]
          have hsh := preprocSlotShift_eq_slot1 ckt T hα_inj hα_ne hm hcap realIn simIn
            preproc online g
          rw [hcongr (y := ⟨couplingShiftPolyPair F e T hα_inj hα_ne
              (affineDiffPoly F e T hα_inj hα_ne ckt (Nat.le_of_lt g.2) realIn simIn
                gate.R gate.tCoeff) 0,
            ((mem_boundedJointEvalKernel_iff F e d α T _).mp
              (couplingShiftPolyPair_mem_boundedKernel hF hF_deg he hd hT hα_inj hα_ne
                (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn
                  gate.R gate.tCoeff)
                (Submodule.zero_mem _)
                (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero]))).1⟩) hsh]
          exact toPair_add_couplingShift hF hF_deg he hd hT hα_inj hα_ne
            (affineDiffPoly_mem_degreeLT hF hF_deg he hd hT hα_inj hα_ne ckt _ realIn simIn
              gate.R gate.tCoeff)
            (Submodule.zero_mem _)
            (by rw [evalOnCoalition_affineDiffPoly, evalOnCoalition_zero]) _
        have hz1 :
            (preprocSlotTape F α hm preproc' (3 * g.1) (lt_of_lt_of_le (by omega) hcap)).2.1.1 =
            (preprocSlotTape F α hm preproc (3 * g.1) (lt_of_lt_of_le (by omega) hcap)).2.1.1 -
              canonicalLiftNoise F e T hα_inj hα_ne (aReal - aSim) := by
          have hz := congrArg MatchedSharingPair.z hslot1
          rw [matchedSharingPairCoupling_z, sub_zero,
            decodePoly_affineDiffPoly hF hF_deg he T hα_inj hα_ne ckt _ realIn simIn
              gate.s gate.S gate.sCoeff] at hz
          have ha : evalAffineComb gate.s gate.S gate.sCoeff
              (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩) -
              evalAffineComb gate.s gate.S gate.sCoeff
              (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩) = -(aReal - aSim) := by
            dsimp only [aReal, aSim]
            rw [GeneralizedMultGate.evalLeft_def, GeneralizedMultGate.evalLeft_def]; ring
          rw [ha, canonicalLiftNoise_neg, ← sub_eq_add_neg] at hz
          exact hz
        have hz2 :
            (preprocSlotTape F α hm preproc' (3 * g.1 + 1)
              (lt_of_lt_of_le (by omega) hcap)).2.1.1 =
            (preprocSlotTape F α hm preproc (3 * g.1 + 1) (lt_of_lt_of_le (by omega) hcap)).2.1.1 -
              canonicalLiftNoise F e T hα_inj hα_ne (bReal - bSim) := by
          have hz := congrArg MatchedSharingPair.z hslot2
          rw [matchedSharingPairCoupling_z, sub_zero,
            decodePoly_affineDiffPoly hF hF_deg he T hα_inj hα_ne ckt _ realIn simIn
              gate.t gate.R gate.tCoeff] at hz
          have hb : evalAffineComb gate.t gate.R gate.tCoeff
              (fun u ↦ ckt.evalWire simIn ⟨u.1, by omega⟩) -
              evalAffineComb gate.t gate.R gate.tCoeff
              (fun u ↦ ckt.evalWire realIn ⟨u.1, by omega⟩) = -(bReal - bSim) := by
            dsimp only [bReal, bSim]
            rw [GeneralizedMultGate.evalRight_def, GeneralizedMultGate.evalRight_def]; ring
          rw [hb, canonicalLiftNoise_neg, ← sub_eq_add_neg] at hz
          exact hz
        have hfA_eq :
            atomicPoly F e aReal ((online.2 g).1.1 -
              (preprocSlotTape F α hm preproc' (3 * g.1)
                (lt_of_lt_of_le (by omega) hcap)).2.1.1) =
            atomicPoly F e aSim ((online.2 g).1.1 -
              (preprocSlotTape F α hm preproc (3 * g.1)
                (lt_of_lt_of_le (by omega) hcap)).2.1.1) +
              canonicalLift F e T hα_inj hα_ne (aReal - aSim) := by
          rw [hz1, sub_sub_eq_add_sub, canonicalLift_def, ← atomicPoly_add, add_sub_cancel]
          congr 1; ring
        have hfB_eq :
            atomicPoly F e bReal ((online.2 g).2.1.1 -
              (preprocSlotTape F α hm preproc' (3 * g.1 + 1)
                (lt_of_lt_of_le (by omega) hcap)).2.1.1) =
            atomicPoly F e bSim ((online.2 g).2.1.1 -
              (preprocSlotTape F α hm preproc (3 * g.1 + 1)
                (lt_of_lt_of_le (by omega) hcap)).2.1.1) +
              canonicalLift F e T hα_inj hα_ne (bReal - bSim) := by
          rw [hz2, sub_sub_eq_add_sub, canonicalLift_def, ← atomicPoly_add, add_sub_cancel]
          congr 1; ring
        rw [hfA_eq, hfB_eq,
          show aSim - aReal = -(aReal - aSim) by ring,
          show bSim - bReal = -(bReal - bSim) by ring,
          canonicalLift_neg, canonicalLift_neg, add_neg_cancel_right, add_neg_cancel_right]
        exact couplingShiftPolyPair_swap F e T hα_inj hα_ne _ _
  · simp only [hidx, ↓reduceDIte, neg_zero]

/-- Swapping `(realIn, simIn)` is the exact two-sided inverse of `couplePreprocTape`. -/
theorem couplePreprocTape_swap_inv {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (preproc : PreprocTape F e d n b)
    (online : OnlineTape B e d ℓ_I C) :
    couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap simIn realIn
      (couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn preproc online) online = preproc := by
  funext r i
  rw [couplePreprocTape, couplePreprocTape, add_assoc]
  suffices hneg : ∀ l : Fin m,
      batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap simIn realIn
        (couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
          realIn simIn preproc online) online r l =
      - batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap realIn simIn
          preproc online r l by
    have hsum :
        (∑ l : Fin m, if honestDealers T hTm l = i then
          batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
            realIn simIn preproc online r l else 0) +
        (∑ l : Fin m, if honestDealers T hTm l = i then
          batchHonestDealerShift hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
            simIn realIn
            (couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
              realIn simIn preproc online) online r l else 0) = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      split_ifs
      · rw [hneg l, add_neg_cancel]
      · simp
    rw [hsum, add_zero]
  intro l
  dsimp only [batchHonestDealerShift]
  set eV := vandermondeBoundedKernelEquiv F e d hα_inj T (honestDealers_injective T hTm)
  set eM := matchedPolyEquiv hF hF_deg he hd
  set Δ₁ : Fin m → boundedJointEvalKernel F e d α T := fun k ↦
    ⟨preprocSlotShift ckt T hα_inj hα_ne hm hcap realIn simIn preproc online r k,
     preprocSlotShift_mem_boundedKernel hF hF_deg he hd ckt hT hα_inj hα_ne hm hcap
       realIn simIn preproc online r k⟩
  set Δ₂ : Fin m → boundedJointEvalKernel F e d α T := fun k ↦
    ⟨preprocSlotShift ckt T hα_inj hα_ne hm hcap simIn realIn
      (couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn preproc online) online r k,
     preprocSlotShift_mem_boundedKernel hF hF_deg he hd ckt hT hα_inj hα_ne hm hcap
       simIn realIn _ online r k⟩
  have hΔ : Δ₂ = -Δ₁ := by
    funext k; apply Subtype.ext
    exact preprocSlotShift_coupled_swap hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn preproc online r k
  have hδ : (eV.symm Δ₂ l).1 = -(eV.symm Δ₁ l).1 := by
    have h := congrArg Subtype.val (show eV.symm Δ₂ l = -(eV.symm Δ₁ l) by
      rw [hΔ, map_neg, Pi.neg_apply])
    exact h
  rw [← map_neg eM.symm]
  congr 1; apply Subtype.ext
  exact hδ

/-- Online tape coupling: shifts each input wire noise $z_i$ by $L_T^{\mathrm{noise}}(x_i - x'_i)$
(which is $0$ for every corrupted party's input wire) while leaving all $P_{\mathsf{king}}$
resharing noises $(z_U, z_V, z_W)$ unchanged (Section V.A, line 372). -/
noncomputable def coupleOnlineTape {n e d ℓ_I C : ℕ} {F : Polynomial B}
    (T : Finset (Fin n)) (hT : T.card ≤ d - (2 * e - 1) + 1)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (online : OnlineTape B e d ℓ_I C) :
    OnlineTape B e d ℓ_I C :=
  (fun i ↦ ⟨(online.1 i).1 + canonicalLiftNoise F e T hα_inj hα_ne (realIn i - simIn i),
            Submodule.add_mem _ (online.1 i).2
              (canonicalLiftNoise_mem_degreeLT F hT hα_inj hα_ne _)⟩,
   online.2)

@[simp] lemma coupleOnlineTape_fst {n e d ℓ_I C : ℕ} {F : Polynomial B}
    (T : Finset (Fin n)) (hT : T.card ≤ d - (2 * e - 1) + 1)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (online : OnlineTape B e d ℓ_I C) (i : Fin ℓ_I) :
    ((coupleOnlineTape T hT hα_inj hα_ne realIn simIn online).1 i).1 =
      (online.1 i).1 + canonicalLiftNoise F e T hα_inj hα_ne (realIn i - simIn i) := by rfl

@[simp] lemma coupleOnlineTape_snd {n e d ℓ_I C : ℕ} {F : Polynomial B}
    (T : Finset (Fin n)) (hT : T.card ≤ d - (2 * e - 1) + 1)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (online : OnlineTape B e d ℓ_I C) :
    (coupleOnlineTape T hT hα_inj hα_ne realIn simIn online).2 = online.2 := by rfl

theorem coupleOnlineTape_swap_inv {n e d ℓ_I C : ℕ} {F : Polynomial B}
    (T : Finset (Fin n)) (hT : T.card ≤ d - (2 * e - 1) + 1)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (online : OnlineTape B e d ℓ_I C) :
    coupleOnlineTape T hT hα_inj hα_ne simIn realIn
      (coupleOnlineTape T hT hα_inj hα_ne realIn simIn online) = online := by
  refine Prod.ext (funext fun i ↦ Subtype.ext ?_) rfl
  rw [coupleOnlineTape_fst, coupleOnlineTape_fst,
    show simIn i - realIn i = -(realIn i - simIn i) by ring, canonicalLiftNoise_neg,
    add_neg_cancel_right]

/-- **Full Two-Phase Simulator Coupling Bijection** on `FullProtocolTape F e d n b ℓ_I C`
(Section V.A, Eqs. 10–12): jointly couples all $b$ preprocessing batches (modifying only $m$ honest
dealers per batch via $M_\iota^{-1} \Delta_r$) and all online input noises, with exact two-sided
inverse given by swapping `realIn` and `simIn`. -/
noncomputable def fullSimulatorRandomnessEquiv {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) :
    FullProtocolTape F e d n b ℓ_I C ≃ FullProtocolTape F e d n b ℓ_I C where
  toFun tape :=
    (couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn tape.1 tape.2,
     coupleOnlineTape T hT hα_inj hα_ne realIn simIn tape.2)
  invFun tape :=
    (couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      simIn realIn tape.1 tape.2,
     coupleOnlineTape T hT hα_inj hα_ne simIn realIn tape.2)
  left_inv tape := by
    refine Prod.ext ?_ (coupleOnlineTape_swap_inv T hT hα_inj hα_ne realIn simIn tape.2)
    exact couplePreprocTape_swap_inv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      realIn simIn tape.1 tape.2
  right_inv tape := by
    refine Prod.ext ?_ (coupleOnlineTape_swap_inv T hT hα_inj hα_ne simIn realIn tape.2)
    exact couplePreprocTape_swap_inv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
      simIn realIn tape.1 tape.2

@[simp] lemma fullSimulatorRandomnessEquiv_fst {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (tape : FullProtocolTape F e d n b ℓ_I C) :
    (fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn tape).1 =
      couplePreprocTape hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn tape.1 tape.2 := by rfl

@[simp] lemma fullSimulatorRandomnessEquiv_snd {n e d b m ℓ_I C ℓ_O : ℕ} {F : Polynomial B}
    (hF : F.Monic) (hF_deg : F.natDegree = e) (he : 1 ≤ e) (hd : 2 * e - 1 ≤ d)
    (ckt : StraightLineCircuit F ℓ_I C ℓ_O) {T : Finset (Fin n)}
    (hT : T.card ≤ d - (2 * e - 1) + 1) (hTm : T.card + m ≤ n)
    {α : Fin n → B} (hα_inj : Function.Injective α) (hα_ne : ∀ i, α i ≠ 0)
    (hm : 0 < m) (hcap : 3 * C ≤ b * m)
    (realIn simIn : Fin ℓ_I → AdjoinRoot F) (tape : FullProtocolTape F e d n b ℓ_I C) :
    (fullSimulatorRandomnessEquiv hF hF_deg he hd ckt hT hTm hα_inj hα_ne hm hcap
        realIn simIn tape).2 =
      coupleOnlineTape T hT hα_inj hα_ne realIn simIn tape.2 := by rfl

end TwoPhaseCoupling

end

end Papers.arxiv_2610_27609
