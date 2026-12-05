module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityPSCircuit
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Approximator Circuit Assembly and Accuracy-Contradiction Helpers (Section 5.2)

This module factors the self-contained quantitative and circuit-assembly stages used in the proof
of `theorem_psllind` (`UnprovabilityPS.lean`):

* `poly_le_two_pow_of_ge`: closed-form polynomial-vs-exponential threshold.
* `length_codeToBits0_unaryCode_bounds` and `length_encCircuit_le`: encoding bit-length bounds.
* `complexity_subst_design_extend`, `complexity_const_bits_le`, `complexity_encPair_bits_le`,
  `complexity_encHist_le`: De Morgan circuit-complexity combinators for fixed-length bitstrings.
* `ps_build_approximator_circuit`: assembles the deterministic approximator circuit `𝒟` deciding
  the prefix event `T' <+: tr' (D_des.extend xL y a')` and outputting `b₁` on prefix vs `b₀`
  outside, with explicit size bound `(2 * r) * (B_chk + 1) + 2`.
* `ps_accuracy_contradiction`: derives `False` from `nat_models_lbSentence_avg_bound`, exact-trace
  agreement, majority-bit agreement off `Pref(T')`, and `lemma_trace` lower bounds.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM

/-! ### Elementary Growth and Circuit-Encoding Length Bounds -/

/-- Closed-form polynomial-vs-exponential domination: for any `C, E : ℕ`, every
`m ≥ (E + 1) * (C * (E + 1) ^ E + 2)` satisfies `C * (m + 1) ^ E ≤ 2 ^ m`. -/
theorem poly_le_two_pow_of_ge (C E : ℕ) :
    ∀ m : ℕ, (E + 1) * (C * (E + 1) ^ E + 2) ≤ m → C * (m + 1) ^ E ≤ 2 ^ m := by
  intro m hm
  set y := m / (E + 1)
  have hy_ge : C * (E + 1) ^ E + 2 ≤ y :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos E)).mpr (by rw [mul_comm]; exact hm)
  have hm_lt : m + 1 ≤ (E + 1) * (y + 1) := by
    have hdiv : (E + 1) * y + m % (E + 1) = m := Nat.div_add_mod m (E + 1)
    have hmod := Nat.mod_lt m (by omega : 0 < E + 1)
    have hmul : (E + 1) * (y + 1) = (E + 1) * y + (E + 1) := by ring
    omega
  have hy_pow : y + 1 ≤ 2 ^ y := by
    have : ∀ k : ℕ, 1 ≤ k → k + 1 ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => decide
        | succ k' =>
          have h1 := ih (by omega)
          rw [pow_succ]; omega
    exact this y (by omega)
  have hC_le : C * (E + 1) ^ E ≤ 2 ^ y := (by omega : C * (E + 1) ^ E ≤ y + 1).trans hy_pow
  have hym : y * (E + 1) ≤ m := by
    rw [mul_comm]; exact Nat.mul_div_le m (E + 1)
  calc C * (m + 1) ^ E
      ≤ C * ((E + 1) * (y + 1)) ^ E := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hm_lt E)
    _ = (C * (E + 1) ^ E) * (y + 1) ^ E := by rw [mul_pow]; ring
    _ ≤ 2 ^ y * (2 ^ y) ^ E := Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hy_pow E)
    _ = 2 ^ (y * (E + 1)) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hym

/-- Bit-length bounds for `codeToBits0 (unaryCode k)`: `k ≤ len + 1` and `len ≤ k + 1`. -/
theorem length_codeToBits0_unaryCode_bounds (k : ℕ) :
    k ≤ (codeToBits0 (unaryCode k)).length + 1 ∧ (codeToBits0 (unaryCode k)).length ≤ k + 1 := by
  refine ⟨?_, ?_⟩
  · have h1 := bitsToCode0_size_le (codeToBits0 (unaryCode k))
    rwa [bitsToCode0_codeToBits0, unaryCode_size] at h1
  · have h2 := length_codeToBits0_le (unaryCode k)
    rwa [unaryCode_size] at h2

/-- Upper bound on the bit-length of `encCircuit 1 ⟨a, C⟩` in terms of `a + C.size`. -/
theorem length_encCircuit_le {a : ℕ} (C : Circuit Boolean.signature a 1) :
    (encCircuit 1 ⟨a, C⟩).length ≤ 64 * (a + C.size + 1) * ((a + C.size).size + 2) := by
  have h := length_encCircuit_le_log C le_rfl
  set W := (a + C.size).size
  have h1 : 2 * (C.size * (8 * W + 33)) ≤ 64 * (a + C.size + 1) * (W + 2) := by nlinarith
  nlinarith

/-! ### Bitstring Circuit-Complexity Combinators -/

/-- Re-indexing the output length of a multi-output Boolean function along an equality `M₁ = M₂`
preserves De Morgan circuit complexity. -/
theorem complexity_cast_out {N M₁ M₂ : ℕ} (h : M₁ = M₂)
    (f : (Fin N → Bool) → Fin M₁ → Bool) :
    complexity interpretation (fun y (j : Fin M₂) => f y (Fin.cast h.symm j)) ≤
      complexity interpretation f := by
  subst h; exact le_rfl

/-- Substitution composition: applying `D.extend xLast y a` after an `IsSubstitutionBits` map on
`w` gives a fixed-length bitstring circuit on `y : Fin N → Bool` of complexity `≤ 2`. -/
theorem complexity_subst_design_extend {n N m' : ℕ}
    (D : Design m' N (n - 1) (2 ^ n)) (xLast : Fin (2 ^ n)) (a : Fin m' → Bool)
    {f : (Fin m' → Bool) → List Bool} (hf : IsSubstitutionBits f) :
    ∃ (M : ℕ), (∀ w, (f w).length = M) ∧
      complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin M) => (f (D.extend xLast y a)).getD j.1 false) ≤ 2 := by
  classical
  obtain ⟨M, ρ, hρ⟩ := hf
  let embLast := (D.block xLast).orderEmbOfFin (D.card_block xLast)
  let ρy : Fin M → Fin N ⊕ Bool := fun j =>
    match ρ j with
    | .inr b => .inr b
    | .inl p =>
      if hp : p ∈ D.block xLast then
        .inl (((D.block xLast).orderIsoOfFin (D.card_block xLast)).symm ⟨p, hp⟩)
      else .inr (a p)
  refine ⟨M, fun w => by rw [hρ w, List.length_ofFn], ?_⟩
  have heq : (fun (y : Fin N → Bool) (j : Fin M) => (f (D.extend xLast y a)).getD j.1 false) =
      substitute ρy := by
    funext y j
    rw [hρ (D.extend xLast y a), List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    simp only [substitute, ρy]
    cases hp : ρ j with
    | inr b => rfl
    | inl p =>
      dsimp only
      split_ifs with hmem
      · have h1 := D.extend_apply_orderEmbOfFin xLast y a
          (((D.block xLast).orderIsoOfFin (D.card_block xLast)).symm ⟨p, hmem⟩)
        have h2 : embLast (((D.block xLast).orderIsoOfFin (D.card_block xLast)).symm ⟨p, hmem⟩) =
            p := by
          dsimp only [embLast]
          rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
        rw [h2] at h1
        exact h1
      · exact D.extend_apply_of_notMem xLast y a hmem
  rw [heq]
  exact complexity_substitute_le_two ρy

/-- Constant bitstring of fixed length `M` has circuit complexity `≤ 2`. -/
theorem complexity_const_bits_le (N : ℕ) (bs : List Bool) :
    complexity interpretation (fun (_ : Fin N → Bool) (j : Fin bs.length) => bs.getD j.1 false) ≤
      2 := by
  let ρ : Fin bs.length → Fin N ⊕ Bool := fun j => .inr bs[j.1]
  have heq : (fun (_ : Fin N → Bool) (j : Fin bs.length) => bs.getD j.1 false) = substitute ρ := by
    funext _ j
    rw [List.getD_eq_getElem _ _ j.2]; rfl
  rw [heq]
  exact complexity_substitute_le_two ρ

/-- Pairing two variable-encoded bitstrings with `encPair encBits encBits` (`frame f₁ ++ f₂`). -/
theorem complexity_encPair_bits_le {N M₁ M₂ : ℕ}
    (f₁ : (Fin N → Bool) → Fin M₁ → Bool) (f₂ : (Fin N → Bool) → Fin M₂ → Bool) :
    complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (2 * M₁ + 1 + M₂)) =>
          (frame (List.ofFn (f₁ y)) ++ List.ofFn (f₂ y)).getD j.1 false) ≤
      complexity interpretation f₁ + complexity interpretation f₂ + 2 := by
  let g₁ : (Fin N → Bool) → Fin (2 * M₁ + 1) → Bool :=
    fun y j => (frame (List.ofFn (f₁ y))).getD j.1 false
  have heq : (fun (y : Fin N → Bool) (j : Fin (2 * M₁ + 1 + M₂)) =>
        (frame (List.ofFn (f₁ y)) ++ List.ofFn (f₂ y)).getD j.1 false) =
      fun y => Fin.append (g₁ y) (f₂ y) := by
    funext y j
    have hlen1 : (frame (List.ofFn (f₁ y))).length = 2 * M₁ + 1 := by simp [length_frame]
    have hlen2 : (List.ofFn (f₂ y)).length = M₂ := List.length_ofFn
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hlen1, hlen2]; exact j.2)]
    by_cases hj : j.1 < 2 * M₁ + 1
    · rw [List.getElem_append_left (by omega)]
      have hcast : j = Fin.castAdd M₂ ⟨j.1, hj⟩ := by ext; rfl
      conv_rhs => rw [hcast, Fin.append_left]
      simp only [g₁, List.getD_eq_getElem _ _ (by rw [hlen1]; exact hj)]
    · have hj2 : j.1 - (2 * M₁ + 1) < M₂ := by have := j.2; omega
      rw [List.getElem_append_right (by omega), List.getElem_ofFn]
      have hcast : j = Fin.natAdd (2 * M₁ + 1) ⟨j.1 - (2 * M₁ + 1), hj2⟩ := by
        ext; simp [Fin.natAdd]; omega
      conv_rhs => rw [hcast, Fin.append_right]
      simp only [hlen1]
  rw [heq]
  have h1 := complexity_finAppend_le g₁ f₂
  have h2 : complexity interpretation g₁ ≤ complexity interpretation f₁ + 2 :=
    complexity_frame_bits_le f₁
  calc complexity interpretation (fun y => Fin.append (g₁ y) (f₂ y))
      ≤ complexity interpretation g₁ + complexity interpretation f₂ := h1
    _ ≤ (complexity interpretation f₁ + 2) + complexity interpretation f₂ :=
        Nat.add_le_add_right h2 _
    _ = complexity interpretation f₁ + complexity interpretation f₂ + 2 := by ring

/-- Framing and flattening `i` constant-length rows `[row_j y]` produces
`encList (encList encBits) (rows y)` of length `i * (4 * R + 3)` and complexity
`≤ i * (S + 4)`. -/
theorem complexity_encHist_le {N R : ℕ}
    (rows : List ((Fin N → Bool) → Fin R → Bool)) (S : ℕ)
    (hrows : ∀ g ∈ rows, complexity interpretation g ≤ S) :
    complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (rows.length * (4 * R + 3))) =>
          (encList (encList encBits) (rows.map fun g => [List.ofFn (g y)])).getD j.1 false) ≤
      rows.length * (S + 4) := by
  have hrow_cx : ∀ g : (Fin N → Bool) → Fin R → Bool, complexity interpretation g ≤ S →
      complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (4 * R + 3)) =>
          (frame (frame (List.ofFn (g y)))).getD j.1 false) ≤ S + 4 := by
    intro g hg
    let g1 : (Fin N → Bool) → Fin (2 * R + 1) → Bool :=
      fun y j => (frame (List.ofFn (g y))).getD j.1 false
    have h1 : complexity interpretation g1 ≤ complexity interpretation g + 2 :=
      complexity_frame_bits_le g
    have h2 : complexity interpretation
        (fun (y : Fin N → Bool) (j : Fin (2 * (2 * R + 1) + 1)) =>
          (frame (List.ofFn (g1 y))).getD j.1 false) ≤
        complexity interpretation g1 + 2 :=
      complexity_frame_bits_le g1
    have hcast : 2 * (2 * R + 1) + 1 = 4 * R + 3 := by omega
    have h3 : (fun (y : Fin N → Bool) (j : Fin (4 * R + 3)) =>
          (frame (frame (List.ofFn (g y)))).getD j.1 false) =
        fun y j => (frame (List.ofFn (g1 y))).getD (Fin.cast hcast.symm j).1 false := by
      funext y j
      have hof : List.ofFn (g1 y) = frame (List.ofFn (g y)) := by
        apply List.ext_getElem (by simp [length_frame])
        intro k _ hk2
        simp only [g1, List.getElem_ofFn, List.getD_eq_getElem _ _ hk2]
      simp only [hof, Fin.val_cast]
    rw [h3]
    have hc := complexity_cast_out hcast
      (fun (y : Fin N → Bool) (j : Fin (2 * (2 * R + 1) + 1)) =>
        (frame (List.ofFn (g1 y))).getD j.1 false)
    exact hc.trans (h2.trans (Nat.add_le_add_right (h1.trans (Nat.add_le_add_right hg 2)) 2))
  let mkRow (g : (Fin N → Bool) → Fin R → Bool) : (Fin N → Bool) → Fin (4 * R + 3) → Bool :=
    fun y j => (frame (frame (List.ofFn (g y)))).getD j.1 false
  have hrew : ∀ (rs : List ((Fin N → Bool) → Fin R → Bool)) (y : Fin N → Bool),
      encList (encList encBits) (rs.map fun g => [List.ofFn (g y)]) =
        ((rs.map mkRow).map fun fg => List.ofFn (fg y)).flatten := by
    intro rs y
    induction rs with
    | nil => simp
    | cons g tl ih =>
      simp only [List.map_cons, encList_cons, encList_nil, List.append_nil, encBits_apply,
        List.flatten_cons, ih]
      congr 1
      apply List.ext_getElem (by simp only [List.length_ofFn, length_frame]; omega)
      intro j h1 _
      simp only [mkRow, List.getElem_ofFn, List.getD_eq_getElem _ _ h1]
  have hbound : ∀ fg ∈ rows.map mkRow, complexity interpretation fg ≤ S + 4 := by
    intro fg hfg
    rcases List.mem_map.mp hfg with ⟨g, hg, rfl⟩
    exact hrow_cx g (hrows g hg)
  have hflat := complexity_flatten_fixed_le (rows.map mkRow) (S + 4) hbound
  have hlen_f : (rows.map mkRow).length = rows.length := List.length_map mkRow
  have hlen_mul : (rows.map mkRow).length * (4 * R + 3) = rows.length * (4 * R + 3) := by
    rw [hlen_f]
  have hfn_eq : (fun (y : Fin N → Bool) (j : Fin (rows.length * (4 * R + 3))) =>
        (encList (encList encBits) (rows.map fun g => [List.ofFn (g y)])).getD j.1 false) =
      fun y j => (((rows.map mkRow).map fun fg => List.ofFn (fg y)).flatten).getD
        (Fin.cast hlen_mul.symm j).1 false := by
    funext y j
    simp only [hrew rows y, Fin.val_cast]
  rw [hfn_eq]
  have hc := complexity_cast_out hlen_mul
    (fun (y : Fin N → Bool) (j : Fin ((rows.map mkRow).length * (4 * R + 3))) =>
      (((rows.map mkRow).map fun fg => List.ofFn (fg y)).flatten).getD j.1 false)
  have hle_rhs : (rows.map mkRow).length * (S + 4) ≤ rows.length * (S + 4) := by rw [hlen_f]
  exact hc.trans (hflat.trans hle_rhs)

/-! ### Approximator Circuit Construction and Accuracy Contradiction -/

/-- Stage A of `theorem_psllind`: assemble the deterministic De Morgan approximator circuit `𝒟`
computing `y ↦ if prefOk y then b₁ else b₀` with size bound `(2 * r) * (B_chk + 1) + 2`. -/
theorem ps_build_approximator_circuit
    {n N M_X P_Z r S_ans C_X' C_NW' C_chk : ℕ}
    (T' : List (Fin (2 ^ n))) (hT'r : T'.length ≤ r)
    (hC_X'_le : C_X' ≤ C_chk) (hC_NW'_le : C_NW' ≤ C_chk)
    (X_of_y : (Fin N → Bool) → List Bool) (hX_len : ∀ y, (X_of_y y).length = M_X)
    (hxIn_cx : complexity interpretation
      (fun (y : Fin N → Bool) (j : Fin M_X) => (X_of_y y).getD j.1 false) ≤ 2)
    (ansFn : Fin (T'.length - 1) → (Fin N → Bool) → Fin P_Z → Bool)
    (hansFn_cx : ∀ j, complexity interpretation (ansFn j) ≤ S_ans)
    (xBits : Fin (2 ^ n) → List Bool) (hxBits_len : ∀ x, (xBits x).length = n)
    (checkXPred' checkNWPred' : (List Bool × ℕ × List (List (List Bool))) × List Bool → Bool)
    (L_X' L_NW' : Language Bool)
    (hC_X' : L_X' ∈ SIZE fun m => C_X' * (m + 1) ^ C_X')
    (hC_NW' : L_NW' ∈ SIZE fun m => C_NW' * (m + 1) ^ C_NW')
    (hL_X'_iff : ∀ q, encPair studentInputEnc encBits q ∈ L_X' ↔ checkXPred' q = true)
    (hL_NW'_iff : ∀ q, encPair studentInputEnc encBits q ∈ L_NW' ↔ checkNWPred' q = true)
    (b₁ b₀ : Bool) :
    let simHist (i : ℕ) (hi : i ≤ T'.length - 1) (y : Fin N → Bool) : List (List (List Bool)) :=
      (List.finRange i).map fun j => [List.ofFn (ansFn ⟨j.1, by omega⟩ y)]
    let roundCheckX (i : Fin T'.length) (y : Fin N → Bool) : Bool :=
      checkXPred' ((X_of_y y, i.1, simHist i.1 (by omega) y), xBits (T'[i.1]'i.2))
    let roundCheckNW (i : Fin (T'.length - 1)) (y : Fin N → Bool) : Bool :=
      checkNWPred' ((X_of_y y, i.1, simHist i.1 (by omega) y), List.ofFn (ansFn i y))
    let allChecks : List (BooleanFunction N) :=
      (List.finRange T'.length).map roundCheckX ++
      (List.finRange (T'.length - 1)).map roundCheckNW
    let prefOk : BooleanFunction N := fun y => allChecks.all fun f => f y
    let M_in_max := 2 * ((2 * M_X + 1) + (2 * r + 1) + r * (4 * P_Z + 3)) + 1 + max n P_Z
    let B_chk := C_chk * (M_in_max + 1) ^ C_chk + r * (S_ans + 4) + S_ans + 16
    ∃ 𝒟 : Circuit Boolean.signature N 1,
      (∀ y : Fin N → Bool, 𝒟.eval interpretation y 0 = if prefOk y then b₁ else b₀) ∧
      𝒟.size ≤ (2 * r) * (B_chk + 1) + 2 := by
  intro simHist roundCheckX roundCheckNW allChecks prefOk M_in_max B_chk
  let xInBits (y : Fin N → Bool) (j : Fin M_X) : Bool := (X_of_y y).getD j.1 false
  have hstIn_cx : ∀ (i : ℕ) (hi : i ≤ T'.length - 1),
      let Lh := i * (4 * P_Z + 3)
      let Mst := 2 * M_X + 1 + (2 * i + 1 + Lh)
      ∃ (encSt : (Fin N → Bool) → Fin Mst → Bool),
        (∀ y, List.ofFn (encSt y) = studentInputEnc (X_of_y y, i, simHist i hi y)) ∧
        complexity interpretation encSt ≤ i * (S_ans + 4) + 6 := by
    intro i hi Lh Mst
    let rows : List ((Fin N → Bool) → Fin P_Z → Bool) :=
      (List.finRange i).map fun j => ansFn ⟨j.1, by omega⟩
    have hrows_len : rows.length = i := by simp [rows]
    have hhist_cx := complexity_encHist_le rows S_ans (fun g hg => by
      rcases List.mem_map.mp hg with ⟨j, _, rfl⟩; exact hansFn_cx _)
    let histBits : (Fin N → Bool) → Fin Lh → Bool := fun y j =>
      (encList (encList encBits) (simHist i hi y)).getD j.1 false
    have hhist_bits_cx : complexity interpretation histBits ≤ i * (S_ans + 4) := by
      have hrew : histBits = fun y j =>
          (encList (encList encBits) (rows.map fun g => [List.ofFn (g y)])).getD
            (Fin.cast (by rw [hrows_len] : rows.length * (4 * P_Z + 3) = Lh).symm j).1 false := by
        funext y j
        simp only [histBits, Fin.val_cast, simHist, rows, List.map_map, Function.comp_def]
      rw [hrew]
      exact (complexity_cast_out (by rw [hrows_len]) _).trans (hhist_cx.trans (by rw [hrows_len]))
    have hhist_len : ∀ y, (encList (encList encBits) (simHist i hi y)).length = Lh := by
      intro y
      have : ∀ (rs : List (List Bool)), (∀ s ∈ rs, s.length = P_Z) →
          (encList (encList encBits) (rs.map fun s => [s])).length = rs.length * (4 * P_Z + 3) := by
        intro rs hrs; induction rs with
        | nil => simp
        | cons s tl ih =>
          simp only [List.map_cons, encList_cons, encList_nil, List.append_nil, encBits_apply,
            List.length_append, length_frame, List.length_cons,
            hrs s (List.mem_cons_self ..), ih fun t ht => hrs t (List.mem_cons_of_mem _ ht)]
          ring
      have h1 := this ((List.finRange i).map fun j => List.ofFn (ansFn ⟨j.1, by omega⟩ y))
        (by intro s hs; rcases List.mem_map.mp hs with ⟨j, _, rfl⟩; simp)
      simpa [simHist, List.map_map, Function.comp_def, Lh] using h1
    let rndBits : (Fin N → Bool) → Fin (2 * i + 1) → Bool := fun _ j =>
      (frame (encUnary i)).getD j.1 false
    have hrnd_len : (frame (encUnary i)).length = 2 * i + 1 := by
      simp [length_frame, encUnary_apply]
    have hrnd_cx : complexity interpretation rndBits ≤ 2 := by
      have hrew : rndBits = fun _ j =>
          (frame (encUnary i)).getD (Fin.cast hrnd_len.symm j).1 false := by
        funext _ j; rfl
      rw [hrew]
      exact (complexity_cast_out hrnd_len _).trans (complexity_const_bits_le N (frame (encUnary i)))
    let innerBits : (Fin N → Bool) → Fin (2 * i + 1 + Lh) → Bool := fun y =>
      Fin.append (rndBits y) (histBits y)
    have h_inner_cx : complexity interpretation innerBits ≤ i * (S_ans + 4) + 2 :=
      (complexity_finAppend_le rndBits histBits).trans (by omega)
    let encSt : (Fin N → Bool) → Fin Mst → Bool := fun y j =>
      (frame (List.ofFn (xInBits y)) ++ List.ofFn (innerBits y)).getD j.1 false
    have h_outer_cx : complexity interpretation encSt ≤ i * (S_ans + 4) + 6 := by
      have hxIn : complexity interpretation xInBits ≤ 2 := hxIn_cx
      exact (complexity_encPair_bits_le xInBits innerBits).trans (by omega)
    refine ⟨encSt, fun y => ?_, h_outer_cx⟩
    have hxIn_of : List.ofFn (xInBits y) = X_of_y y := by
      apply List.ext_getElem (by rw [List.length_ofFn, hX_len])
      intro j _ h2; rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
    have hinner_of : List.ofFn (innerBits y) =
        frame (encUnary i) ++ encList (encList encBits) (simHist i hi y) := by
      apply List.ext_getElem (by rw [List.length_ofFn, List.length_append, hrnd_len, hhist_len])
      intro j h1 _
      rw [List.length_ofFn] at h1
      rw [List.getElem_ofFn]
      by_cases hj : j < 2 * i + 1
      · have hcast : (⟨j, h1⟩ : Fin (2 * i + 1 + Lh)) = Fin.castAdd Lh ⟨j, hj⟩ := rfl
        rw [hcast, List.getElem_append_left (by omega)]
        simp only [innerBits, Fin.append_left, rndBits]
        exact List.getD_eq_getElem _ _ (by omega)
      · have hj2 : j - (2 * i + 1) < Lh := by omega
        have hcast : (⟨j, h1⟩ : Fin (2 * i + 1 + Lh)) =
            Fin.natAdd (2 * i + 1) ⟨j - (2 * i + 1), hj2⟩ := by
          ext; simp [Fin.natAdd]; omega
        rw [hcast, List.getElem_append_right (by omega)]
        simp only [innerBits, Fin.append_right, histBits, hrnd_len]
        exact List.getD_eq_getElem _ _ (by rw [hhist_len]; exact hj2)
    apply List.ext_getElem (by
      simp only [List.length_ofFn, encPair_apply, encBits_apply,
        List.length_append, length_frame, hX_len, hrnd_len, hhist_len, Mst])
    intro j h1 _
    rw [List.getElem_ofFn]
    simp only [encSt, encPair_apply, encBits_apply, hxIn_of, hinner_of]
    rw [List.getD_eq_getElem _ _ (by
      simp only [List.length_append, length_frame, hX_len, hrnd_len, hhist_len]
      rw [List.length_ofFn] at h1; exact h1)]
  have hallChecks_cx : ∀ f ∈ allChecks, complexity interpretation (single f) ≤ B_chk := by
    intro f hf
    simp only [allChecks, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hf
    rcases hf with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨encSt, hencSt_of, hencSt_cx⟩ := hstIn_cx i.1 (by omega)
      let Mst := 2 * M_X + 1 + (2 * i.1 + 1 + i.1 * (4 * P_Z + 3))
      let tBits : (Fin N → Bool) → Fin n → Bool := fun _ j => (xBits (T'[i.1]'i.2)).getD j.1 false
      have ht_cx : complexity interpretation tBits ≤ 2 := by
        have hrew : tBits = fun _ j =>
            (xBits (T'[i.1]'i.2)).getD (Fin.cast (hxBits_len (T'[i.1]'i.2)).symm j).1 false := by
          funext _ j; rfl
        rw [hrew]
        exact (complexity_cast_out (hxBits_len (T'[i.1]'i.2)) _).trans
          (complexity_const_bits_le N _)
      let pairBits : (Fin N → Bool) → Fin (2 * Mst + 1 + n) → Bool := fun y j =>
        (frame (List.ofFn (encSt y)) ++ List.ofFn (tBits y)).getD j.1 false
      have hpair_cx : complexity interpretation pairBits ≤ i.1 * (S_ans + 4) + 10 :=
        (complexity_encPair_bits_le encSt tBits).trans (by omega)
      have hfun_eq : roundCheckX i = fun y => L_X'.slice (2 * Mst + 1 + n) (pairBits y) := by
        funext y
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
        have hof : List.ofFn (pairBits y) =
            encPair studentInputEnc encBits
              ((X_of_y y, i.1, simHist i.1 (by omega) y), xBits (T'[i.1]'i.2)) := by
          have ht_of : List.ofFn (tBits y) = xBits (T'[i.1]'i.2) := by
            apply List.ext_getElem (by rw [List.length_ofFn, hxBits_len])
            intro j _ h2; rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2
          have hraw : encPair studentInputEnc encBits
              ((X_of_y y, i.1, simHist i.1 (by omega) y), xBits (T'[i.1]'i.2)) =
              frame (List.ofFn (encSt y)) ++ List.ofFn (tBits y) := by
            rw [encPair_apply, encBits_apply, hencSt_of y, ht_of]
          rw [hraw]
          apply List.ext_getElem (by simp [List.length_ofFn, length_frame, Mst])
          intro j _ h2
          rw [List.getElem_ofFn]
          exact List.getD_eq_getElem _ _ h2
        rw [hof]
        exact (hL_X'_iff _).symm
      rw [hfun_eq]
      have hcx := complexity_mem_PPoly_comp_bits_le hC_X' pairBits hpair_cx
      have hM_le : 2 * Mst + 1 + n ≤ M_in_max := by
        have hi_le : i.1 ≤ r := by have := i.2; omega
        have hmul : i.1 * (4 * P_Z + 3) ≤ r * (4 * P_Z + 3) := Nat.mul_le_mul_right _ hi_le
        have hmax : n ≤ max n P_Z := le_max_left _ _
        dsimp only [M_in_max, Mst]; omega
      have hC1 : C_X' * (2 * Mst + 1 + n + 1) ^ C_X' ≤ C_chk * (M_in_max + 1) ^ C_chk :=
        Nat.mul_le_mul hC_X'_le
          ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) hC_X'_le))
      have hi_S : i.1 * (S_ans + 4) ≤ r * (S_ans + 4) :=
        Nat.mul_le_mul_right _ (by have := i.2; omega)
      exact hcx.trans (by dsimp only [B_chk]; omega)
    · obtain ⟨encSt, hencSt_of, hencSt_cx⟩ := hstIn_cx i.1 (by omega)
      let Mst := 2 * M_X + 1 + (2 * i.1 + 1 + i.1 * (4 * P_Z + 3))
      let pairBits : (Fin N → Bool) → Fin (2 * Mst + 1 + P_Z) → Bool := fun y j =>
        (frame (List.ofFn (encSt y)) ++ List.ofFn (ansFn i y)).getD j.1 false
      have hpair_cx : complexity interpretation pairBits ≤ i.1 * (S_ans + 4) + S_ans + 8 :=
        (complexity_encPair_bits_le encSt (ansFn i)).trans (by have := hansFn_cx i; omega)
      have hfun_eq : roundCheckNW i = fun y => L_NW'.slice (2 * Mst + 1 + P_Z) (pairBits y) := by
        funext y
        rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
        have hof : List.ofFn (pairBits y) =
            encPair studentInputEnc encBits
              ((X_of_y y, i.1, simHist i.1 (by omega) y), List.ofFn (ansFn i y)) := by
          have hraw : encPair studentInputEnc encBits
              ((X_of_y y, i.1, simHist i.1 (by omega) y), List.ofFn (ansFn i y)) =
              frame (List.ofFn (encSt y)) ++ List.ofFn (ansFn i y) := by
            rw [encPair_apply, encBits_apply, hencSt_of y]
          rw [hraw]
          apply List.ext_getElem (by simp [List.length_ofFn, length_frame, Mst])
          intro j _ h2
          rw [List.getElem_ofFn]
          exact List.getD_eq_getElem _ _ h2
        rw [hof]
        exact (hL_NW'_iff _).symm
      rw [hfun_eq]
      have hcx := complexity_mem_PPoly_comp_bits_le hC_NW' pairBits hpair_cx
      have hM_le : 2 * Mst + 1 + P_Z ≤ M_in_max := by
        have hi_le : i.1 ≤ r := by have := i.2; omega
        have hmul : i.1 * (4 * P_Z + 3) ≤ r * (4 * P_Z + 3) := Nat.mul_le_mul_right _ hi_le
        have hmax : P_Z ≤ max n P_Z := le_max_right _ _
        dsimp only [M_in_max, Mst]; omega
      have hC1 : C_NW' * (2 * Mst + 1 + P_Z + 1) ^ C_NW' ≤ C_chk * (M_in_max + 1) ^ C_chk :=
        Nat.mul_le_mul hC_NW'_le
          ((Nat.pow_le_pow_left (by omega) _).trans
            (Nat.pow_le_pow_right (Nat.succ_pos _) hC_NW'_le))
      have hi_S : i.1 * (S_ans + 4) ≤ r * (S_ans + 4) :=
        Nat.mul_le_mul_right _ (by have := i.2; omega)
      exact hcx.trans (by dsimp only [B_chk]; omega)
  let approxFun : BooleanFunction N := fun y => if prefOk y then b₁ else b₀
  obtain ⟨𝒟, h𝒟_comp, h𝒟_sz⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single approxFun)
  refine ⟨𝒟, fun y => ?_, ?_⟩
  · have h1 := congrFun (h𝒟_comp y) 0
    simpa only [single, approxFun] using h1
  · have h1 : complexity interpretation (single approxFun) ≤
        complexity interpretation (single prefOk) + 1 :=
      complexity_ite_const_le prefOk b₁ b₀
    have h2 : complexity interpretation (single prefOk) ≤ allChecks.length * (B_chk + 1) + 1 :=
      complexity_all_list_le allChecks B_chk hallChecks_cx
    have hlen_c : allChecks.length ≤ 2 * r := by
      simp only [allChecks, List.length_append, List.length_map, List.length_finRange]; omega
    have h3 := Nat.mul_le_mul_right (B_chk + 1) hlen_c
    rw [h𝒟_sz]
    omega

/-- Stage B of `theorem_psllind`: pure-`ℕ` accuracy contradiction between the average-case lower
bound `agree.card ≤ 2^N / 2 + 2^N / S`, the trace lower bounds `2^N ≤ P_c * K` and
`(2n - 3) * P_c ≤ 3n * E_c`, exact agreement on `Exact(T')`, and majority agreement outside
`Pref(T')`, whenever `S = 2^(n^(p*(k+3)))`, `16 ≤ n`, `1 ≤ p`, `2 ≤ k`, and `tLen ≤ n^k`. -/
theorem ps_accuracy_contradiction {n N p k tLen S : ℕ} {A : Set (List Bool)}
    {prefEv exactEv : (Fin N → Bool) → Prop}
    [DecidablePred prefEv] [DecidablePred exactEv] [DecidablePred (· ∈ A)]
    (𝒟 : Circuit Boolean.signature N 1) (b₁ b₀ : Bool)
    (hn16 : 16 ≤ n) (hp : 1 ≤ p) (hk2 : 2 ≤ k) (htLen : tLen ≤ n ^ k)
    (hS_eq : S = 2 ^ (n ^ (p * (k + 3))))
    (hexact_imp_pref : ∀ y, exactEv y → prefEv y)
    (h𝒟_pref : ∀ y, prefEv y → 𝒟.eval interpretation y 0 = b₁)
    (h𝒟_nonpref : ∀ y, ¬ prefEv y → 𝒟.eval interpretation y 0 = b₀)
    (hb₁_exact : ∀ y, exactEv y → b₁ = decide (List.ofFn y ∈ A))
    (hb₀_maj : b₀ = decide
      ((Finset.univ.filter fun y : Fin N → Bool => ¬ prefEv y).card ≤
        2 * ((Finset.univ.filter fun y : Fin N → Bool => ¬ prefEv y).filter
          fun y => List.ofFn y ∈ A).card))
    (hP_lb : 2 ^ N ≤ (Finset.univ.filter prefEv).card * (n * 3 ^ (tLen - 1) * 2 ^ (n * tLen)))
    (hE_lb : (2 * n - 3) * (Finset.univ.filter prefEv).card ≤
      3 * n * (Finset.univ.filter exactEv).card)
    (havg_ub : Finset.card (Finset.univ.filter fun y : Fin N → Bool =>
      𝒟.eval interpretation y 0 = decide (List.ofFn y ∈ A)) ≤ 2 ^ N / 2 + 2 ^ N / S) :
    False := by
  set agree := Finset.univ.filter fun y : Fin N → Bool =>
    𝒟.eval interpretation y 0 = decide (List.ofFn y ∈ A)
  set prefSet := Finset.univ.filter prefEv
  set exactSet := Finset.univ.filter exactEv
  set nonPref := Finset.univ.filter fun y : Fin N → Bool => ¬ prefEv y
  set nonPrefTrue := nonPref.filter fun y : Fin N → Bool => List.ofFn y ∈ A
  set P_c := prefSet.card
  set K := n * 3 ^ (tLen - 1) * 2 ^ (n * tLen)
  have hdisj_EN : Disjoint exactSet nonPref :=
    Finset.disjoint_left.mpr fun y h1 h2 => by
      simp only [exactSet, nonPref, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 (hexact_imp_pref y h1)
  have hexact_sub : exactSet ⊆ agree := by
    intro y hy
    simp only [exactSet, agree, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rw [h𝒟_pref y (hexact_imp_pref y hy), hb₁_exact y hy]
  have hnonPref_agree : nonPref.card ≤ 2 * (nonPref ∩ agree).card := by
    set nonPrefFalse := nonPref.filter fun y : Fin N → Bool => List.ofFn y ∉ A
    have hpart : nonPrefTrue.card + nonPrefFalse.card = nonPref.card := by
      have hdisj : Disjoint nonPrefTrue nonPrefFalse := Finset.disjoint_left.mpr fun y h1 h2 => by
        simp only [nonPrefTrue, nonPrefFalse, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
      have hunion : nonPrefTrue ∪ nonPrefFalse = nonPref := by
        ext y; simp only [Finset.mem_union, nonPrefTrue, nonPrefFalse, Finset.mem_filter]
        exact ⟨fun h => h.elim (fun h => h.1) (fun h => h.1),
          fun h => (Classical.em (List.ofFn y ∈ A)).imp (fun hA => ⟨h, hA⟩) (fun hA => ⟨h, hA⟩)⟩
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    by_cases hmaj : nonPref.card ≤ 2 * nonPrefTrue.card
    · have hb0 : b₀ = true := by rw [hb₀_maj]; exact decide_eq_true hmaj
      have hsub : nonPrefTrue ⊆ nonPref ∩ agree := by
        intro y hy
        simp only [nonPrefTrue, nonPref, agree, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and] at hy ⊢
        exact ⟨hy.1, by rw [h𝒟_nonpref y hy.1, hb0, decide_eq_true hy.2]⟩
      have := Finset.card_le_card hsub; omega
    · have hb0 : b₀ = false := by rw [hb₀_maj]; exact decide_eq_false hmaj
      have hsub : nonPrefFalse ⊆ nonPref ∩ agree := by
        intro y hy
        simp only [nonPrefFalse, nonPref, agree, Finset.mem_inter, Finset.mem_filter,
          Finset.mem_univ, true_and] at hy ⊢
        exact ⟨hy.1, by rw [h𝒟_nonpref y hy.1, hb0, decide_eq_false hy.2]⟩
      have := Finset.card_le_card hsub; omega
  have hcard_agree_lb : 2 * exactSet.card + nonPref.card ≤ 2 * agree.card := by
    have hdisj2 : Disjoint exactSet (nonPref ∩ agree) :=
      Disjoint.mono_right Finset.inter_subset_left hdisj_EN
    have hsub : exactSet ∪ (nonPref ∩ agree) ⊆ agree :=
      Finset.union_subset hexact_sub Finset.inter_subset_right
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2] at hle
    omega
  have hpart_PN : P_c + nonPref.card = 2 ^ N := by
    have hdisj : Disjoint prefSet nonPref := Finset.disjoint_left.mpr fun y h1 h2 => by
      simp only [prefSet, nonPref, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h2 h1
    have hunion : prefSet ∪ nonPref = Finset.univ := by
      ext y; simp only [Finset.mem_union, prefSet, nonPref, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact Classical.em _
    rw [show P_c = prefSet.card from rfl, ← Finset.card_union_of_disjoint hdisj, hunion,
      Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h6n_lb : 3 * n * 2 ^ N + (n - 6) * P_c ≤ 6 * n * agree.card := by
    have h1 : 6 * n * exactSet.card + 3 * n * nonPref.card ≤ 6 * n * agree.card := by
      have := Nat.mul_le_mul_left (3 * n) hcard_agree_lb
      have hEq1 : 3 * n * (2 * exactSet.card + nonPref.card) =
          6 * n * exactSet.card + 3 * n * nonPref.card := by ring
      have hEq2 : 3 * n * (2 * agree.card) = 6 * n * agree.card := by ring
      omega
    have h2 : 2 * ((2 * n - 3) * P_c) ≤ 6 * n * exactSet.card := by
      have := Nat.mul_le_mul_left 2 hE_lb
      have hEq : 2 * (3 * n * exactSet.card) = 6 * n * exactSet.card := by ring
      omega
    have h3 : 3 * n * 2 ^ N = 3 * n * P_c + 3 * n * nonPref.card := by
      rw [← hpart_PN, mul_add]
    have h4 : 2 * ((2 * n - 3) * P_c) = 3 * n * P_c + (n - 6) * P_c := by
      have hn6 : 2 * (2 * n - 3) = 3 * n + (n - 6) := by omega
      calc 2 * ((2 * n - 3) * P_c) = (2 * (2 * n - 3)) * P_c := by ring
        _ = (3 * n + (n - 6)) * P_c := by rw [hn6]
        _ = 3 * n * P_c + (n - 6) * P_c := by ring
    omega
  have h6n_ub : 6 * n * agree.card ≤ 3 * n * 2 ^ N + 6 * n * (2 ^ N / S) := by
    have h1 := Nat.mul_le_mul_left (6 * n) havg_ub
    have hdiv2 : 6 * n * (2 ^ N / 2) ≤ 3 * n * 2 ^ N := by
      have : 2 * (2 ^ N / 2) ≤ 2 ^ N := Nat.mul_div_le (2 ^ N) 2
      nlinarith
    rw [mul_add] at h1
    omega
  have hcomb : (n - 6) * P_c ≤ 6 * n * (2 ^ N / S) := by omega
  have hS_le_K : (n - 6) * S ≤ 6 * n * K := by
    have hmul : (n - 6) * (2 ^ N * S) ≤ 6 * n * K * 2 ^ N := by
      have h1 := Nat.mul_le_mul_right (S * K) hcomb
      have h3 : (n - 6) * (2 ^ N * S) ≤ (n - 6) * P_c * (S * K) := by
        calc (n - 6) * (2 ^ N * S) = (n - 6) * S * 2 ^ N := by ring
          _ ≤ (n - 6) * S * (P_c * K) := Nat.mul_le_mul_left _ hP_lb
          _ = (n - 6) * P_c * (S * K) := by ring
      have h4 : 6 * n * (2 ^ N / S) * (S * K) ≤ 6 * n * K * 2 ^ N := by
        have hdiv : S * (2 ^ N / S) ≤ 2 ^ N := Nat.mul_div_le (2 ^ N) S
        calc 6 * n * (2 ^ N / S) * (S * K) = (6 * n * K) * (S * (2 ^ N / S)) := by ring
          _ ≤ (6 * n * K) * 2 ^ N := Nat.mul_le_mul_left _ hdiv
      exact h3.trans (h1.trans h4)
    have h2Npos : 0 < 2 ^ N := Nat.two_pow_pos N
    have hEqL : (n - 6) * (2 ^ N * S) = ((n - 6) * S) * 2 ^ N := by ring
    rw [hEqL] at hmul
    exact Nat.le_of_mul_le_mul_right hmul h2Npos
  have hK_lt_S : 6 * n * K < (n - 6) * S := by
    have h3pow : 3 ^ (tLen - 1) ≤ 2 ^ (2 * n ^ k) := by
      calc 3 ^ (tLen - 1) ≤ 4 ^ (tLen - 1) := Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (2 * (tLen - 1)) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 2 ^ (2 * n ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2nt : 2 ^ (n * tLen) ≤ 2 ^ (n ^ (k + 1)) := by
      have : n * tLen ≤ n ^ (k + 1) := by
        calc n * tLen ≤ n * n ^ k := Nat.mul_le_mul_left n htLen
          _ = n ^ (k + 1) := by rw [pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) this
    have h6n2 : 6 * n * n ≤ 2 ^ (n ^ (k + 1)) := by
      have h1 : 6 * n * n ≤ n ^ 3 := by
        calc 6 * n * n ≤ n * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (by omega))
          _ = n ^ 3 := by ring
      have h2 : n ^ 3 ≤ n ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      exact (h1.trans h2).trans Nat.lt_two_pow_self.le
    have h6nK_le : 6 * n * K ≤ 2 ^ (4 * n ^ (k + 1)) := by
      have h2nk_le : 2 * n ^ k ≤ 2 * n ^ (k + 1) :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by omega))
      calc 6 * n * K = (6 * n * n) * 3 ^ (tLen - 1) * 2 ^ (n * tLen) := by
            dsimp only [K]; ring
        _ ≤ 2 ^ (n ^ (k + 1)) * 2 ^ (2 * n ^ k) * 2 ^ (n ^ (k + 1)) :=
            Nat.mul_le_mul (Nat.mul_le_mul h6n2 h3pow) h2nt
        _ = 2 ^ (n ^ (k + 1) + 2 * n ^ k + n ^ (k + 1)) := by rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ (4 * n ^ (k + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hexp_lt : 4 * n ^ (k + 1) < n ^ (p * (k + 3)) := by
      have h1 : 4 * n ^ (k + 1) < n ^ (k + 3) := by
        have h16 : 4 < n ^ 2 := by nlinarith
        calc 4 * n ^ (k + 1) < n ^ 2 * n ^ (k + 1) :=
              Nat.mul_lt_mul_of_pos_right h16 (Nat.pow_pos (by omega))
          _ = n ^ (k + 3) := by rw [← pow_add]; congr 1; omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by nlinarith))
    have hS_gt : 2 ^ (4 * n ^ (k + 1)) < S := by
      rw [hS_eq]
      exact Nat.pow_lt_pow_right (by norm_num) hexp_lt
    have hn6 : 1 ≤ n - 6 := by omega
    calc 6 * n * K ≤ 2 ^ (4 * n ^ (k + 1)) := h6nK_le
      _ < S := hS_gt
      _ ≤ (n - 6) * S := Nat.le_mul_of_pos_left S hn6
  omega

end Papers.arxiv_2602_19934
