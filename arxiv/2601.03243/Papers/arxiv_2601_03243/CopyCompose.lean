module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Grier, Jackson Morris, Kewen Wu,
   "$\mathsf{QAC}^0$ Contains $\mathsf{TC}^0$ (with Many Copies of the Input)",
   arXiv:2601.03243, https://arxiv.org/abs/2601.03243. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03243.WStateTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Factored Wire Embedding and Disjoint Quantum Circuit Composition

Reusable quantum circuit composition primitives for Sections 4.2 and Appendix C of
`arXiv:2601.03243`:

* `Papers.arxiv_2601_03243.repeatCopies`: concatenate `m` identical copies of an `n`-bit string.
* `Papers.arxiv_2601_03243.measureProb_sub_le_two_mul_norm_sub`: measurement probability
  Lipschitz bound `|Pr_ψ(E) - Pr_φ(E)| ≤ 2 ‖ψ - φ‖`.
* `Papers.arxiv_2601_03243.eval_mapWires_factor`: wire-mapped circuit action on states factored
  across `range e` and its complement.
* `Papers.arxiv_2601_03243.parallel_disjoint_eval_ket`: product-state formula for parallel
  disjoint circuits on a basis input.
* `Papers.arxiv_2601_03243.compose_disjoint_children`: disjoint parallel composition of child
  circuits into a parent circuit, providing both the noisy `1 - 4 √(∑ ε_j + ε_Q)` bound and the
  exact product-sum formula for clean Boolean combiners.
-/

public section

namespace Papers.arxiv_2601_03243

open Cslib Cslib.Quantum Cslib.BitString Finset

/-- Concatenate `m` identical copies of an `n`-bit string `x` into a `(m * n)`-bit string. -/
def repeatCopies (m : ℕ) {n : ℕ} (x : BitString n) : BitString (m * n) :=
  fun q => x (finProdFinEquiv.symm q).2

/-- Evaluation of `repeatCopies m x` at block `r` and coordinate `i`. -/
theorem repeatCopies_apply {m n : ℕ} (x : BitString n) (r : Fin m) (i : Fin n)
    (h : r.1 * n + i.1 < m * n) :
    repeatCopies m x ⟨r.1 * n + i.1, h⟩ = x i := by
  have heq : (⟨r.1 * n + i.1, h⟩ : Fin (m * n)) = finProdFinEquiv (r, i) := by
    apply Fin.ext; simp [finProdFinEquiv]; ring
  rw [repeatCopies, heq, Equiv.symm_apply_apply]

/-- Slicing a contiguous `m₁ * n` block starting at offset `off * n` from `repeatCopies m₂ x`
yields `repeatCopies m₁ x`. -/
theorem repeatCopies_block {m₁ m₂ n : ℕ} (x : BitString n) (off : ℕ) (t : Fin (m₁ * n))
    (h : off * n + t.1 < m₂ * n) :
    repeatCopies m₂ x ⟨off * n + t.1, h⟩ = repeatCopies m₁ x t := by
  have hmod : ∀ {k : ℕ} (q : Fin (k * n)),
      ((finProdFinEquiv (m := k) (n := n)).symm q).2.1 = q.1 % n := fun q => by
    have hq : ((finProdFinEquiv.symm q).2 : ℕ) + n * ((finProdFinEquiv.symm q).1 : ℕ) = q.1 := by
      simpa [finProdFinEquiv] using congrArg Fin.val (finProdFinEquiv.apply_symm_apply q)
    rw [← hq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ((finProdFinEquiv.symm q).2).2]
  simp only [repeatCopies]
  congr 1; apply Fin.ext
  rw [hmod, hmod]
  exact Nat.mul_add_mod_self_right off n t.1

/-- For normalized quantum states `ψ, φ`, any computational-basis measurement event `E` satisfies
`|Pr_ψ(E) - Pr_φ(E)| ≤ 2 · ‖ψ - φ‖`. -/
theorem measureProb_sub_le_two_mul_norm_sub {N : ℕ} (ψ φ : Qubits N)
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (E : Finset (Fin N → Bool)) :
    |measureProb ψ E - measureProb φ E| ≤ 2 * ‖ψ - φ‖ := by
  let proj (v : Qubits N) : Qubits N := WithLp.toLp 2 fun z => if z ∈ E then v.ofLp z else 0
  have hproj_sq : ∀ v : Qubits N, ‖proj v‖ ^ 2 = measureProb v E := fun v => by
    rw [EuclideanSpace.norm_sq_eq, measureProb]
    have hterm : ∀ z : Fin N → Bool, ‖(proj v).ofLp z‖ ^ 2 =
        if z ∈ E then ‖v.ofLp z‖ ^ 2 else 0 := fun z => by
      dsimp only [proj]; split_ifs <;> simp
    simp_rw [hterm, ← Finset.sum_filter]
    congr 1; ext z; simp
  have hproj_le : ∀ v : Qubits N, ‖proj v‖ ≤ ‖v‖ := fun v => by
    have h1 : ‖proj v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [hproj_sq v, ← measureProb_univ v]
      exact measureProb_le_measureProb_univ v E
    nlinarith [norm_nonneg (proj v), norm_nonneg v]
  have hproj_sub : proj ψ - proj φ = proj (ψ - φ) := by
    ext z; simp only [proj, WithLp.ofLp_sub, Pi.sub_apply]; split_ifs <;> simp
  have hdiff : |‖proj ψ‖ - ‖proj φ‖| ≤ ‖ψ - φ‖ :=
    (abs_norm_sub_norm_le (proj ψ) (proj φ)).trans (by rw [hproj_sub]; exact hproj_le (ψ - φ))
  have hsum : ‖proj ψ‖ + ‖proj φ‖ ≤ 2 := by
    linarith [hproj_le ψ, hproj_le φ]
  have hfac : measureProb ψ E - measureProb φ E =
      (‖proj ψ‖ - ‖proj φ‖) * (‖proj ψ‖ + ‖proj φ‖) := by
    rw [← hproj_sq ψ, ← hproj_sq φ]; ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc |‖proj ψ‖ - ‖proj φ‖| * (‖proj ψ‖ + ‖proj φ‖)
      ≤ ‖ψ - φ‖ * 2 := mul_le_mul hdiff hsum (add_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _)
    _ = 2 * ‖ψ - φ‖ := mul_comm _ _

/-- Wire-mapped circuit action on any state whose amplitudes factor as `extAmp z * ψ(z ∘ e)` where
`extAmp` depends only on coordinates outside `range e`. -/
theorem eval_mapWires_factor {k N : ℕ} (e : Fin k ↪ Fin N) (C : LayeredCircuit k) (ψ : Qubits k)
    (extAmp : (Fin N → Bool) → ℂ)
    (hext : ∀ z₁ z₂ : Fin N → Bool, AgreeOff e z₁ z₂ → extAmp z₁ = extAmp z₂) :
    (C.mapWires e).eval (WithLp.toLp 2 fun z => extAmp z * ψ.ofLp (z ∘ e)) =
      WithLp.toLp 2 fun z => extAmp z * (C.eval ψ).ofLp (z ∘ e) := by
  let B0 : Finset (Fin N → Bool) := Finset.univ.filter fun b => ∀ s : Fin k, b (e s) = false
  have hdecomp : ∀ v : Qubits k,
      (WithLp.toLp 2 fun z => extAmp z * v.ofLp (z ∘ e) : Qubits N) =
        ∑ b ∈ B0, extAmp b • embedState e b v := by
    intro v
    ext z
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      embedState_apply]
    let bz : Fin N → Bool := fun q => if ∃ s : Fin k, e s = q then false else z q
    have hbz_mem : bz ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s => by
      simp [bz]⟩
    have hbz_agree : AgreeOff e z bz := fun q hq => by simp [bz, hq]
    rw [Finset.sum_eq_single bz]
    · rw [ite_eq_left hbz_agree, hext bz z hbz_agree.symm]
    · intro b hb hne
      have hnot : ¬AgreeOff e z b := fun hag => hne (funext fun q => by
        by_cases hq : ∃ s : Fin k, e s = q
        · obtain ⟨s, rfl⟩ := hq
          have hbs := (Finset.mem_filter.mp hb).2 s
          simp [bz, hbs]
        · rw [← hag q (forall_not_of_not_exists hq)]; simp [bz, hq])
      rw [ite_eq_right hnot, mul_zero]
    · intro h; exact absurd hbz_mem h
  rw [hdecomp ψ, map_sum]
  have hterm : ∀ b ∈ B0,
      (C.mapWires e).eval (extAmp b • embedState e b ψ) =
        extAmp b • embedState e b (C.eval ψ) := fun b _ => by
    rw [map_smul, LayeredCircuit.eval_mapWires_embedState]
  rw [Finset.sum_congr rfl hterm, ← hdecomp (C.eval ψ)]

/-- Product-state formula for running `K` circuits on pairwise disjoint wire subsets of `Fin N`. -/
theorem parallel_disjoint_eval_ket {K N : ℕ} {w : Fin K → ℕ}
    (C : (j : Fin K) → LayeredCircuit (w j))
    (e : (j : Fin K) → Fin (w j) ↪ Fin N)
    (hdisj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ a b, e j₁ a ≠ e j₂ b)
    (hCdisj : ((List.finRange K).map fun j => (C j).mapWires (e j)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂))
    (init : Fin N → Bool) :
    ((LayeredCircuit.parallel ((List.finRange K).map fun j => (C j).mapWires (e j)) hCdisj).eval
        (ket init)) =
      WithLp.toLp 2 fun z : Fin N → Bool =>
        (if ∀ q : Fin N, (∀ j : Fin K, ∀ s : Fin (w j), e j s ≠ q) → z q = init q
          then (1 : ℂ) else 0) *
          ∏ j : Fin K, ((C j).eval (ket (init ∘ e j))).ofLp (z ∘ e j) := by
  rw [LayeredCircuit.eval_parallel]
  have hstep : ∀ (l : ℕ) (hl : l ≤ K),
      (LayeredCircuit.concat (((List.finRange K).take l).map fun j =>
          (C j).mapWires (e j))).eval (ket init) =
        WithLp.toLp 2 fun z : Fin N → Bool =>
          (if ∀ q : Fin N, (∀ j : Fin K, j.1 < l → ∀ s : Fin (w j), e j s ≠ q) → z q = init q
            then (1 : ℂ) else 0) *
            ∏ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < l),
              ((C j).eval (ket (init ∘ e j))).ofLp (z ∘ e j) := by
    intro l hl
    induction l with
    | zero =>
      ext z
      simp only [List.take_zero, List.map_nil, LayeredCircuit.concat_nil,
        LayeredCircuit.eval_empty, ket_apply, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true,
        Finset.filter_false, Finset.prod_empty, mul_one]
      exact if_congr ⟨fun h q _ => congrFun h q, fun h => funext fun q => h q trivial⟩ rfl rfl
    | succ l ihl =>
      have hlt : l < (List.finRange K).length := by simp; omega
      rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_singleton,
        LayeredCircuit.eval_concat_append, ihl (by omega)]
      simp only [LayeredCircuit.concat_cons, LayeredCircuit.concat_nil,
        LayeredCircuit.eval_comp, LayeredCircuit.eval_empty]
      let j₀ : Fin K := ⟨l, hl⟩
      have hget : (List.finRange K)[l]'hlt = j₀ := by simp [j₀]
      rw [hget]
      let extAmp (z : Fin N → Bool) : ℂ :=
        (if ∀ q : Fin N, (∀ j : Fin K, j.1 < l + 1 → ∀ s : Fin (w j), e j s ≠ q) → z q = init q
          then (1 : ℂ) else 0) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < l),
            ((C j).eval (ket (init ∘ e j))).ofLp (z ∘ e j)
      have hext : ∀ z₁ z₂ : Fin N → Bool, AgreeOff (e j₀) z₁ z₂ → extAmp z₁ = extAmp z₂ := by
        intro z₁ z₂ hag
        dsimp only [extAmp]
        congr 1
        · refine if_congr ⟨fun h q hq => ?_, fun h q hq => ?_⟩ rfl rfl
          · rw [← hag q (fun s hs => hq j₀ (by dsimp [j₀]; omega) s hs)]; exact h q hq
          · rw [hag q (fun s hs => hq j₀ (by dsimp [j₀]; omega) s hs)]; exact h q hq
        · refine Finset.prod_congr rfl fun j hj => ?_
          have hjlt : j.1 < l := (Finset.mem_filter.mp hj).2
          have hjne : j ≠ j₀ := fun h => by have := congrArg Fin.val h; dsimp [j₀] at this; omega
          exact congrArg (fun u => ((C j).eval (ket (init ∘ e j))).ofLp u)
            (funext fun s => hag (e j s) (fun s' hs' => hdisj j₀ j hjne.symm s' s hs'))
      have hrewrite :
          (WithLp.toLp 2 fun z : Fin N → Bool =>
            (if ∀ q : Fin N, (∀ j : Fin K, j.1 < l → ∀ s : Fin (w j), e j s ≠ q) → z q = init q
              then (1 : ℂ) else 0) *
              ∏ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < l),
                ((C j).eval (ket (init ∘ e j))).ofLp (z ∘ e j) : Qubits N) =
          WithLp.toLp 2 fun z : Fin N → Bool => extAmp z * (ket (init ∘ e j₀)).ofLp (z ∘ e j₀) := by
        ext z
        simp only [extAmp, ket_apply]
        by_cases h1 : ∀ q : Fin N, (∀ j : Fin K, j.1 < l + 1 → ∀ s : Fin (w j), e j s ≠ q) →
            z q = init q
        · by_cases h2 : z ∘ e j₀ = init ∘ e j₀
          · have h12 : ∀ q : Fin N, (∀ j : Fin K, j.1 < l → ∀ s : Fin (w j), e j s ≠ q) →
                z q = init q := fun q hq => by
              by_cases hj0 : ∃ s : Fin (w j₀), e j₀ s = q
              · obtain ⟨s, rfl⟩ := hj0; exact congrFun h2 s
              · exact h1 q fun j hj s hs => by
                  by_cases hje : j.1 = l
                  · have hje' : j = j₀ := Fin.ext hje
                    subst hje'; exact hj0 ⟨s, hs⟩
                  · exact hq j (by omega) s hs
            rw [ite_eq_left h12, ite_eq_left h1, ite_eq_left h2, mul_one]
          · have hnot12 : ¬(∀ q : Fin N, (∀ j : Fin K, j.1 < l → ∀ s : Fin (w j), e j s ≠ q) →
                z q = init q) := fun hall => h2 (funext fun s => hall (e j₀ s) fun j hj s' hs' =>
              hdisj j j₀ (fun h => by have := congrArg Fin.val h; dsimp [j₀] at this; omega) s' s
                hs')
            rw [ite_eq_right hnot12, ite_eq_left h1, ite_eq_right h2, zero_mul, mul_zero]
        · have hnot12 : ¬(∀ q : Fin N, (∀ j : Fin K, j.1 < l → ∀ s : Fin (w j), e j s ≠ q) →
              z q = init q) := fun hall => h1 fun q hq => hall q fun j hj => hq j (by omega)
          rw [ite_eq_right hnot12, ite_eq_right h1, zero_mul, zero_mul]
      rw [hrewrite, eval_mapWires_factor (e j₀) (C j₀) (ket (init ∘ e j₀)) extAmp hext]
      ext z
      dsimp only
      have hfilt : Finset.univ.filter (fun j : Fin K => j.1 < l + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin K => j.1 < l)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]; omega
      have hnotmem : j₀ ∉ Finset.univ.filter (fun j : Fin K => j.1 < l) := by simp [j₀]
      rw [hfilt, Finset.prod_insert hnotmem]
      dsimp only [extAmp]; ring
  have h := hstep K le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [h]
  ext z
  dsimp only
  have hfilt : Finset.univ.filter (fun j : Fin K => j.1 < K) = Finset.univ := by
    ext j; simp
  rw [hfilt]
  congr 1
  exact if_congr ⟨fun h q hq => h q fun j _ => hq j, fun h q hq => h q fun j => hq j j.2⟩ rfl rfl

/-- Elementary product lower bound: if `0 ≤ ε j` and `1 - ε j ≤ p j ≤ 1`, then
`1 - ∑ ε j ≤ ∏ p j`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (p ε : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i ≤ 1)
    (hε0 : ∀ i ∈ s, 0 ≤ ε i) (hle : ∀ i ∈ s, 1 - ε i ≤ p i) :
    1 - ∑ i ∈ s, ε i ≤ ∏ i ∈ s, p i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hih := ih (fun i hi => hp0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hp1 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hε0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hle i (Finset.mem_insert_of_mem hi))
    have hpa0 : 0 ≤ p a := hp0 a (Finset.mem_insert_self a s)
    have hpa1 : p a ≤ 1 := hp1 a (Finset.mem_insert_self a s)
    have hεa : 0 ≤ ε a := hε0 a (Finset.mem_insert_self a s)
    have hlea : 1 - ε a ≤ p a := hle a (Finset.mem_insert_self a s)
    have hprod0 : 0 ≤ ∏ i ∈ s, p i :=
      Finset.prod_nonneg fun i hi => hp0 i (Finset.mem_insert_of_mem hi)
    by_cases hneg : 1 - ε a ≤ 0
    · have hsum_nn : 0 ≤ ∑ i ∈ s, ε i :=
        Finset.sum_nonneg fun i hi => hε0 i (Finset.mem_insert_of_mem hi)
      have : 0 ≤ p a * ∏ i ∈ s, p i := mul_nonneg hpa0 hprod0
      linarith
    · have h1 : (1 - ε a) * (1 - ∑ i ∈ s, ε i) ≤ p a * ∏ i ∈ s, p i := by
        by_cases h2 : 1 - ∑ i ∈ s, ε i ≤ 0
        · have : (1 - ε a) * (1 - ∑ i ∈ s, ε i) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
          have : 0 ≤ p a * ∏ i ∈ s, p i := mul_nonneg hpa0 hprod0
          linarith
        · exact mul_le_mul hlea hih (by linarith) hpa0
      have hsum_nn : 0 ≤ ∑ i ∈ s, ε i :=
        Finset.sum_nonneg fun i hi => hε0 i (Finset.mem_insert_of_mem hi)
      nlinarith [mul_nonneg hεa hsum_nn]

/-- Prefix sums of a function `f : Fin K → ℕ` up to `t ≤ K`. -/
def prefixSum {K : ℕ} (f : Fin K → ℕ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin K => j.1 < t), f j

/-- `prefixSum f 0 = 0`. -/
theorem prefixSum_zero {K : ℕ} (f : Fin K → ℕ) : prefixSum f 0 = 0 := by
  simp [prefixSum]

/-- `prefixSum f (j + 1) = prefixSum f j + f j`. -/
theorem prefixSum_succ {K : ℕ} (f : Fin K → ℕ) (j : Fin K) :
    prefixSum f (j.1 + 1) = prefixSum f j.1 + f j := by
  dsimp only [prefixSum]
  have hfilt : Finset.univ.filter (fun i : Fin K => i.1 < j.1 + 1) =
      insert j (Finset.univ.filter (fun i : Fin K => i.1 < j.1)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert (by simp), add_comm]

/-- Monotonicity of `prefixSum`. -/
theorem prefixSum_mono {K : ℕ} (f : Fin K → ℕ) {a b : ℕ} (h : a ≤ b) :
    prefixSum f a ≤ prefixSum f b :=
  Finset.sum_le_sum_of_subset fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega

/-- Full prefix sum equals the total sum over `Fin K`. -/
theorem prefixSum_full {K : ℕ} (f : Fin K → ℕ) : prefixSum f K = ∑ j : Fin K, f j := by
  dsimp only [prefixSum]
  congr 1; ext j; simp

/-- Disjoint parallel composition of `K` circuits `C j` followed by a parent circuit `Q` on their
`K` output qubits: builds a single `QAC` circuit `C_top` satisfying BOTH the exact product-sum
formula when `Q` cleanly computes a Boolean function AND the general `1 - 4 √(∑ ε_j + ε_Q)`
noisy composition bound. -/
theorem compose_disjoint_children {K aQ : ℕ} (inW ancW : Fin K → ℕ)
    (C : (j : Fin K) → LayeredCircuit (inW j + ancW j + 1))
    (hCB : ∀ j, (C j).IsOver QACGateSet)
    (Q : LayeredCircuit (K + aQ + 1)) (hQB : Q.IsOver QACGateSet) :
    let inTot := ∑ j : Fin K, inW j
    let aTot := (∑ j : Fin K, (ancW j + 1)) + aQ
    ∃ Ctop : LayeredCircuit (inTot + aTot + 1),
      Ctop.IsOver QACGateSet ∧
      Ctop.depth ≤ (Finset.univ.sup fun j : Fin K => (C j).depth) + Q.depth ∧
      Ctop.gateCount = (∑ j : Fin K, (C j).gateCount) + Q.gateCount ∧
      (∀ (x : BitString inTot) (y : BitString K) (b : Bool) (εC : Fin K → ℝ) (εQ : ℝ),
        (∀ j, 0 ≤ εC j) → 0 ≤ εQ →
        (∀ j, 1 - εC j ≤ measureProb
          ((C j).run (initBasis fun i : Fin (inW j) => x ⟨prefixSum inW j.1 + i.1, by
            have h1 := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
            rw [prefixSum_succ, prefixSum_full] at h1; omega⟩))
          (lastQubitEvent (inW j) (ancW j) (y j))) →
        1 - εQ ≤ measureProb (Q.run (initBasis y)) (lastQubitEvent K aQ b) →
        1 - 4 * Real.sqrt ((∑ j : Fin K, εC j) + εQ) ≤
          measureProb (Ctop.run (initBasis x)) (lastQubitEvent inTot aTot b)) ∧
      (∀ (g : BitString K → Bool), CleanComputes Q g →
        ∀ (x : BitString inTot) (b : Bool),
          measureProb (Ctop.run (initBasis x)) (lastQubitEvent inTot aTot b) =
            ∑ y ∈ Finset.univ.filter (fun y : BitString K => g y = b),
              ∏ j : Fin K, measureProb
                ((C j).run (initBasis fun i : Fin (inW j) => x ⟨prefixSum inW j.1 + i.1, by
                  have h1 := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
                  rw [prefixSum_succ, prefixSum_full] at h1; omega⟩))
                (lastQubitEvent (inW j) (ancW j) (y j))) := by
  intro inTot aTot
  let ancTot := ∑ j : Fin K, ancW j
  have haTot_eq : aTot = ancTot + K + aQ := by
    dsimp only [aTot, ancTot]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  let N := inTot + aTot + 1
  let eChild (j : Fin K) : Fin (inW j + ancW j + 1) ↪ Fin N :=
    ⟨fun s =>
      if h1 : s.1 < inW j then
        ⟨prefixSum inW j.1 + s.1, by
          have hle := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
          rw [prefixSum_succ, prefixSum_full] at hle; dsimp only [N, inTot]; omega⟩
      else if h2 : s.1 < inW j + ancW j then
        ⟨inTot + prefixSum ancW j.1 + (s.1 - inW j), by
          have hle := prefixSum_mono ancW (show j.1 + 1 ≤ K from j.2)
          rw [prefixSum_succ, prefixSum_full] at hle; dsimp only [N]; omega⟩
      else
        ⟨inTot + ancTot + j.1, by dsimp only [N]; omega⟩,
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      have hi_le := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
      rw [prefixSum_succ, prefixSum_full] at hi_le
      have ha_le := prefixSum_mono ancW (show j.1 + 1 ≤ K from j.2)
      rw [prefixSum_succ, prefixSum_full] at ha_le
      by_cases h1 : s₁.1 < inW j <;> by_cases h2 : s₂.1 < inW j
      · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      · simp only [h1, h2, ↓reduceDIte] at hv
        by_cases h2' : s₂.1 < inW j + ancW j <;> simp only [h2', ↓reduceDIte] at hv <;> omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        by_cases h1' : s₁.1 < inW j + ancW j <;> simp only [h1', ↓reduceDIte] at hv <;> omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        by_cases h1' : s₁.1 < inW j + ancW j <;> by_cases h2' : s₂.1 < inW j + ancW j
        · simp only [h1', h2', ↓reduceDIte] at hv; exact Fin.ext (by omega)
        · simp only [h1', h2', ↓reduceDIte] at hv; omega
        · simp only [h1', h2', ↓reduceDIte] at hv; omega
        · exact Fin.ext (by omega)⟩
  have heChild_apply : ∀ (j : Fin K) (s : Fin (inW j + ancW j + 1)), eChild j s =
      if h1 : s.1 < inW j then
        ⟨prefixSum inW j.1 + s.1, by
          have hle := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
          rw [prefixSum_succ, prefixSum_full] at hle; dsimp only [N, inTot]; omega⟩
      else if h2 : s.1 < inW j + ancW j then
        ⟨inTot + prefixSum ancW j.1 + (s.1 - inW j), by
          have hle := prefixSum_mono ancW (show j.1 + 1 ≤ K from j.2)
          rw [prefixSum_succ, prefixSum_full] at hle; dsimp only [N]; omega⟩
      else
        ⟨inTot + ancTot + j.1, by dsimp only [N]; omega⟩ := fun _ _ => rfl
  have heChild_disj : ∀ j₁ j₂ : Fin K, j₁ ≠ j₂ → ∀ a b, eChild j₁ a ≠ eChild j₂ b := by
    intro j₁ j₂ hne a b heq
    have hlt_or : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := by
      have : j₁.1 ≠ j₂.1 := fun h => hne (Fin.ext h); omega
    have haux : ∀ (u v : Fin K) (sa : Fin (inW u + ancW u + 1)) (sb : Fin (inW v + ancW v + 1)),
        u.1 < v.1 → eChild u sa ≠ eChild v sb := by
      intro u v sa sb huv h
      have hv := congrArg Fin.val h
      rw [heChild_apply, heChild_apply] at hv
      have hu_i := prefixSum_mono inW (show u.1 + 1 ≤ v.1 by omega)
      rw [prefixSum_succ] at hu_i
      have hv_i := prefixSum_mono inW (show v.1 + 1 ≤ K from v.2)
      rw [prefixSum_succ, prefixSum_full] at hv_i
      have hu_a := prefixSum_mono ancW (show u.1 + 1 ≤ v.1 by omega)
      rw [prefixSum_succ] at hu_a
      have hv_a := prefixSum_mono ancW (show v.1 + 1 ≤ K from v.2)
      rw [prefixSum_succ, prefixSum_full] at hv_a
      by_cases ha1 : sa.1 < inW u <;> by_cases hb1 : sb.1 < inW v
      · simp only [ha1, hb1, ↓reduceDIte] at hv; omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases hb2 : sb.1 < inW v + ancW v <;> simp only [hb2, ↓reduceDIte] at hv <;> omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : sa.1 < inW u + ancW u <;> simp only [ha2, ↓reduceDIte] at hv <;> omega
      · simp only [ha1, hb1, ↓reduceDIte] at hv
        by_cases ha2 : sa.1 < inW u + ancW u <;> by_cases hb2 : sb.1 < inW v + ancW v <;>
          simp only [ha2, hb2, ↓reduceDIte] at hv <;> omega
    rcases hlt_or with h | h
    · exact haux j₁ j₂ a b h heq
    · exact haux j₂ j₁ b a h heq.symm
  let eOut : Fin (K + aQ + 1) ↪ Fin N :=
    ⟨fun s =>
      if h1 : s.1 < K then ⟨inTot + ancTot + s.1, by dsimp only [N]; omega⟩
      else if h2 : s.1 < K + aQ then ⟨inTot + ancTot + K + (s.1 - K), by dsimp only [N]; omega⟩
      else Fin.last (inTot + aTot),
     fun s₁ s₂ h => by
      have hv := congrArg Fin.val h; dsimp only at hv
      by_cases h1 : s₁.1 < K <;> by_cases h2 : s₂.1 < K
      · simp only [h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      · simp only [h1, h2, ↓reduceDIte] at hv
        by_cases h2' : s₂.1 < K + aQ <;> simp only [h2', ↓reduceDIte, Fin.val_last] at hv <;> omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        by_cases h1' : s₁.1 < K + aQ <;> simp only [h1', ↓reduceDIte, Fin.val_last] at hv <;> omega
      · simp only [h1, h2, ↓reduceDIte] at hv
        by_cases h1' : s₁.1 < K + aQ <;> by_cases h2' : s₂.1 < K + aQ <;>
          simp only [h1', h2', ↓reduceDIte, Fin.val_last] at hv <;> exact Fin.ext (by omega)⟩
  have heOut_apply : ∀ s : Fin (K + aQ + 1), eOut s =
      if h1 : s.1 < K then ⟨inTot + ancTot + s.1, by omega⟩
      else if h2 : s.1 < K + aQ then ⟨inTot + ancTot + K + (s.1 - K), by omega⟩
      else Fin.last (inTot + aTot) := fun _ => rfl
  have hCdisj : ((List.finRange K).map fun j => (C j).mapWires (eChild j)).Pairwise
      (fun A B => ∀ g₁ ∈ A.toCircuit, ∀ g₂ ∈ B.toCircuit, PlacedGateDisjoint g₁ g₂) := by
    rw [List.pairwise_map]
    exact (List.nodup_finRange K).imp fun {j₁ j₂} hj =>
      LayeredCircuit.disjoint_mapWires_of_disjoint (heChild_disj j₁ j₂ hj) _ _
  let Par : LayeredCircuit N :=
    LayeredCircuit.parallel ((List.finRange K).map fun j => (C j).mapWires (eChild j)) hCdisj
  let Ctop : LayeredCircuit N := Par.comp (Q.mapWires eOut)
  -- Key structural properties shared by both probability formulas:
  have heChild_last : ∀ j : Fin K,
      eChild j (Fin.last (inW j + ancW j)) = eOut ⟨j.1, by omega⟩ := fun j => by
    rw [heChild_apply, heOut_apply, dite_eq_right (by simp), dite_eq_right (by simp),
      dite_eq_left j.2]
  have heOut_last : eOut (Fin.last (K + aQ)) = Fin.last (inTot + aTot) := by
    rw [heOut_apply, dite_eq_right (by simp), dite_eq_right (by simp)]
  have hdisj_out_nonlast : ∀ (j : Fin K) (s : Fin (inW j + ancW j + 1)) (r : Fin (K + aQ + 1)),
      eChild j s = eOut r → s = Fin.last (inW j + ancW j) ∧ r = ⟨j.1, by omega⟩ := by
    intro j s r h
    have hv := congrArg Fin.val h
    rw [heChild_apply, heOut_apply] at hv
    have hi_le := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
    rw [prefixSum_succ, prefixSum_full] at hi_le
    have ha_le := prefixSum_mono ancW (show j.1 + 1 ≤ K from j.2)
    rw [prefixSum_succ, prefixSum_full] at ha_le
    by_cases hs1 : s.1 < inW j
    · rw [dite_eq_left hs1] at hv
      by_cases hr1 : r.1 < K
      · rw [dite_eq_left hr1] at hv; dsimp at hv; omega
      · rw [dite_eq_right hr1] at hv
        by_cases hr2 : r.1 < K + aQ <;> simp only [hr2, ↓reduceDIte, Fin.val_last] at hv <;> omega
    · rw [dite_eq_right hs1] at hv
      by_cases hs2 : s.1 < inW j + ancW j
      · rw [dite_eq_left hs2] at hv
        by_cases hr1 : r.1 < K
        · rw [dite_eq_left hr1] at hv; dsimp at hv; omega
        · rw [dite_eq_right hr1] at hv
          by_cases hr2 : r.1 < K + aQ <;> simp only [hr2, ↓reduceDIte, Fin.val_last] at hv <;> omega
      · rw [dite_eq_right hs2] at hv
        by_cases hr1 : r.1 < K
        · rw [dite_eq_left hr1] at hv; dsimp at hv
          exact ⟨Fin.ext (by simp; omega), Fin.ext (by dsimp; omega)⟩
        · rw [dite_eq_right hr1] at hv
          by_cases hr2 : r.1 < K + aQ <;> simp only [hr2, ↓reduceDIte, Fin.val_last] at hv <;> omega
  -- Explicit decomposition of `Ctop.run (initBasis x)` by child outputs `y : BitString K`:
  have hCtop_decomp : ∀ (x : BitString inTot),
      let xBlk (j : Fin K) : BitString (inW j) := fun i => x ⟨prefixSum inW j.1 + i.1, by
        have h1 := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
        rw [prefixSum_succ, prefixSum_full] at h1; omega⟩
      let ψj (j : Fin K) : Qubits (inW j + ancW j + 1) := (C j).run (initBasis (xBlk j))
      let extY (y : BitString K) (z : Fin N → Bool) : ℂ :=
        (if ∀ q : Fin N, (∀ j : Fin K, ∀ s : Fin (inW j + ancW j + 1), eChild j s ≠ q) →
            (∀ r : Fin (K + aQ + 1), eOut r ≠ q) → z q = false then (1 : ℂ) else 0) *
          ∏ j : Fin K, (ψj j).ofLp (Function.update (z ∘ eChild j) (Fin.last (inW j +
            ancW j)) (y j))
      Ctop.run (initBasis x) =
        ∑ y : BitString K,
          WithLp.toLp 2 fun z : Fin N → Bool =>
            extY y z * (Q.run (initBasis y)).ofLp (z ∘ eOut) := by
    intro x xBlk ψj extY
    have hcomp_init : ∀ j : Fin K, initBasis (a := aTot) x ∘ eChild j = initBasis (xBlk j) := by
      intro j; funext s
      rw [Function.comp_apply, heChild_apply]
      have hi_le := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
      rw [prefixSum_succ, prefixSum_full] at hi_le
      by_cases hs1 : s.1 < inW j
      · rw [dite_eq_left hs1, initBasis_apply, initBasis_apply, dite_eq_left (by dsimp only; omega),
          dite_eq_left hs1]
      · rw [dite_eq_right hs1]
        by_cases hs2 : s.1 < inW j + ancW j
        · rw [dite_eq_left hs2, initBasis_apply, initBasis_apply,
            dite_eq_right (by dsimp only; omega), dite_eq_right hs1]
        · rw [dite_eq_right hs2, initBasis_apply, initBasis_apply,
            dite_eq_right (by dsimp only; omega), dite_eq_right hs1]
    have hPar_run : Par.eval (ket (initBasis (a := aTot) x)) =
        ∑ y : BitString K,
          WithLp.toLp 2 fun z : Fin N → Bool =>
            extY y z * (ket (initBasis (a := aQ) y)).ofLp (z ∘ eOut) := by
      rw [parallel_disjoint_eval_ket C eChild heChild_disj hCdisj (initBasis x)]
      ext z
      simp only [WithLp.ofLp_sum, Finset.sum_apply, ket_apply]
      let yz : BitString K := fun j => z (eOut ⟨j.1, by omega⟩)
      have hinit_off : ∀ q : Fin N, (∀ j : Fin K, ∀ s, eChild j s ≠ q) →
          initBasis (a := aTot) x q = false := by
        intro q hq
        rw [initBasis_apply, dite_eq_right]
        intro hlt
        -- Find the unique `j : Fin K` with `prefixSum inW j ≤ q.1 < prefixSum inW (j+1)`.
        have hex : ∃ j : Fin K, prefixSum inW j.1 ≤ q.1 ∧ q.1 < prefixSum inW (j.1 + 1) := by
          have haux : ∀ t : ℕ, t ≤ K → q.1 < prefixSum inW t →
              ∃ j : Fin K, prefixSum inW j.1 ≤ q.1 ∧ q.1 < prefixSum inW (j.1 + 1) := by
            intro t
            induction t with
            | zero => intro _ h0; rw [prefixSum_zero] at h0; omega
            | succ t iht =>
              intro ht hlt'
              by_cases hlt0 : q.1 < prefixSum inW t
              · exact iht (by omega) hlt0
              · exact ⟨⟨t, ht⟩, by dsimp only; omega, hlt'⟩
          exact haux K le_rfl (by rwa [prefixSum_full])
        obtain ⟨j, hj1, hj2⟩ := hex
        rw [prefixSum_succ] at hj2
        have hEq : eChild j ⟨q.1 - prefixSum inW j.1, by omega⟩ = q := by
          rw [heChild_apply, dite_eq_left (by dsimp only; omega)]
          exact Fin.ext (by dsimp; omega)
        exact hq j _ hEq
      have hterm_ne : ∀ y : BitString K, y ≠ yz →
          extY y z * (if z ∘ eOut = initBasis (a := aQ) y then (1 : ℂ) else 0) = 0 := by
        intro y hy
        have hne : z ∘ eOut ≠ initBasis (a := aQ) y := fun heq => hy (funext fun j => by
          have hj := congrFun heq ⟨j.1, by omega⟩
          simp only [Function.comp_apply, initBasis_apply, j.2, ↓reduceDIte] at hj
          exact hj.symm)
        simp [hne]
      rw [Finset.sum_eq_single yz (fun y _ hy => hterm_ne y hy)
        (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hrest : ∀ q : Fin N, (∀ j : Fin K, ∀ s, eChild j s ≠ q) → z q = initBasis x q
      · rw [ite_eq_left hrest]
        have hsub : ∀ q : Fin N, (∀ j : Fin K, ∀ s, eChild j s ≠ q) →
            (∀ r : Fin (K + aQ + 1), eOut r ≠ q) → z q = false := fun q h1 _ => by
          rw [hrest q h1, hinit_off q h1]
        have hzOut : z ∘ eOut = initBasis (a := aQ) yz := by
          funext r
          rw [Function.comp_apply, initBasis_apply]
          by_cases hr : r.1 < K
          · rw [dite_eq_left hr]
          · rw [dite_eq_right hr]
            have hnotC : ∀ j : Fin K, ∀ s, eChild j s ≠ eOut r := fun j s h => by
              have hr' := (hdisj_out_nonlast j s r h).2
              have := congrArg Fin.val hr'; dsimp at this; omega
            rw [hrest (eOut r) hnotC, hinit_off (eOut r) hnotC]
        dsimp only [extY]
        rw [ite_eq_left hsub, ite_eq_left hzOut, mul_one]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        have hupd : Function.update (z ∘ eChild j) (Fin.last (inW j + ancW j)) (yz j) =
            z ∘ eChild j := by
          funext s
          by_cases hs : s = Fin.last (inW j + ancW j)
          · subst hs; rw [Function.update_self, Function.comp_apply, heChild_last]
          · rw [Function.update_of_ne hs]
        rw [hupd, hcomp_init j]
        dsimp only [ψj]; rw [LayeredCircuit.run_eq_eval_ket]
      · rw [ite_eq_right hrest, zero_mul]
        by_cases hzOut : z ∘ eOut = initBasis (a := aQ) yz
        · have hnotSub : ¬(∀ q : Fin N, (∀ j : Fin K, ∀ s, eChild j s ≠ q) →
              (∀ r : Fin (K + aQ + 1), eOut r ≠ q) → z q = false) := by
            intro hall; apply hrest; intro q hq
            rw [hinit_off q hq]
            by_cases hmem : ∃ r : Fin (K + aQ + 1), eOut r = q
            · obtain ⟨r, rfl⟩ := hmem
              have hrge : ¬(r.1 < K) := fun hrlt =>
                hq ⟨r.1, hrlt⟩ (Fin.last _) (by rw [heChild_last])
              have := congrFun hzOut r
              rw [Function.comp_apply, initBasis_apply, dite_eq_right hrge] at this
              exact this
            · exact hall q hq (forall_not_of_not_exists hmem)
          dsimp only [extY]; rw [ite_eq_right hnotSub]; simp
        · simp [hzOut]
    have hextY_indep : ∀ (y : BitString K) (z₁ z₂ : Fin N → Bool),
        AgreeOff eOut z₁ z₂ → extY y z₁ = extY y z₂ := by
      intro y z₁ z₂ hag
      dsimp only [extY]
      congr 1
      · refine if_congr ⟨fun h q h1 h2 => ?_, fun h q h1 h2 => ?_⟩ rfl rfl
        · rw [← hag q h2]; exact h q h1 h2
        · rw [hag q h2]; exact h q h1 h2
      · refine Finset.prod_congr rfl fun j _ => ?_
        refine congrArg (fun u => (ψj j).ofLp u) (funext fun s => ?_)
        by_cases hs : s = Fin.last (inW j + ancW j)
        · subst hs; simp
        · rw [Function.update_of_ne hs, Function.update_of_ne hs, Function.comp_apply,
            Function.comp_apply]
          exact hag (eChild j s) fun r hr => hs (hdisj_out_nonlast j s r hr.symm).1
    rw [LayeredCircuit.run_eq_eval_ket]
    dsimp only [Ctop]
    rw [LayeredCircuit.eval_comp, hPar_run, map_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [eval_mapWires_factor eOut Q (ket (initBasis y)) (extY y) (hextY_indep y),
      LayeredCircuit.run_eq_eval_ket]
  -- Exact norm squared of `extY y` over all `z` agreeing with a fixed `w` on `range eOut`:
  have hextY_norm_sq : ∀ (x : BitString inTot) (y : BitString K),
      let xBlk (j : Fin K) : BitString (inW j) := fun i => x ⟨prefixSum inW j.1 + i.1, by
        have h1 := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
        rw [prefixSum_succ, prefixSum_full] at h1; omega⟩
      let ψj (j : Fin K) : Qubits (inW j + ancW j + 1) := (C j).run (initBasis (xBlk j))
      let extY (z : Fin N → Bool) : ℂ :=
        (if ∀ q : Fin N, (∀ j : Fin K, ∀ s : Fin (inW j + ancW j + 1), eChild j s ≠ q) →
            (∀ r : Fin (K + aQ + 1), eOut r ≠ q) → z q = false then (1 : ℂ) else 0) *
          ∏ j : Fin K, (ψj j).ofLp (Function.update (z ∘ eChild j) (Fin.last (inW j +
            ancW j)) (y j))
      ∀ (v : Qubits (K + aQ + 1)) (E : Finset (Fin (K + aQ + 1) → Bool)),
        measureProb (WithLp.toLp 2 fun z : Fin N → Bool => extY z * v.ofLp (z ∘ eOut))
            (Finset.univ.filter fun z => z ∘ eOut ∈ E) =
          (∏ j : Fin K, measureProb (ψj j) (lastQubitEvent (inW j) (ancW j) (y j))) *
            measureProb v E := by
    intro x y xBlk ψj extY v E
    rw [measureProb, measureProb]
    -- Reindex `z : Fin N → Bool` via `(w, rest)` where `w = z ∘ eOut` and `rest` is the tuple of
    -- non-output bits of each child `j` (plus off-support bits forced to `false`)!
    let NonOut := ∀ j : Fin K, Fin (inW j + ancW j) → Bool
    let buildZ (w : Fin (K + aQ + 1) → Bool) (u : NonOut) : Fin N → Bool := fun q =>
      if h1 : ∃ r : Fin (K + aQ + 1), eOut r = q then w h1.choose
      else if h2 : ∃ j : Fin K, ∃ s : Fin (inW j + ancW j), eChild j s.castSucc = q then
        u h2.choose h2.choose_spec.choose
      else false
    have hbuild_out : ∀ w u r, buildZ w u (eOut r) = w r := fun w u r => by
      dsimp only [buildZ]
      have hex : ∃ r', eOut r' = eOut r := ⟨r, rfl⟩
      rw [dite_eq_left hex, eOut.injective hex.choose_spec]
    have hbuild_child : ∀ w u j (s : Fin (inW j + ancW j)),
        buildZ w u (eChild j s.castSucc) = u j s := fun w u j s => by
      dsimp only [buildZ]
      have hno1 : ¬∃ r : Fin (K + aQ + 1), eOut r = eChild j s.castSucc := by
        rintro ⟨r, hr⟩
        have hs := (hdisj_out_nonlast j s.castSucc r hr.symm).1
        exact Fin.castSucc_ne_last s hs
      have hex2 : ∃ j' : Fin K, ∃ s' : Fin (inW j' + ancW j'),
          eChild j' s'.castSucc = eChild j s.castSucc := ⟨j, s, rfl⟩
      rw [dite_eq_right hno1, dite_eq_left hex2]
      have hgen : ∀ (j' : Fin K) (s' : Fin (inW j' + ancW j')),
          eChild j' s'.castSucc = eChild j s.castSucc → u j' s' = u j s := by
        intro j' s' hspec
        have hjEq : j' = j := by_contra fun hne => heChild_disj j' j hne _ _ hspec
        subst hjEq
        rw [Fin.castSucc_injective _ ((eChild j').injective hspec)]
      exact hgen hex2.choose hex2.choose_spec.choose hex2.choose_spec.choose_spec
    have hbuild_off : ∀ w u q, (∀ j s, eChild j s ≠ q) → (∀ r, eOut r ≠ q) →
        buildZ w u q = false := fun w u q h1 h2 => by
      dsimp only [buildZ]
      rw [dite_eq_right (by rintro ⟨r, hr⟩; exact h2 r hr),
        dite_eq_right (by rintro ⟨j, s, hs⟩; exact h1 j s.castSucc hs)]
    have hsum_eq :
        ∑ z ∈ Finset.univ.filter (fun z : Fin N → Bool => z ∘ eOut ∈ E),
          ‖extY z * v.ofLp (z ∘ eOut)‖ ^ 2 =
        ∑ p ∈ E ×ˢ (Finset.univ : Finset NonOut),
          ‖extY (buildZ p.1 p.2) * v.ofLp p.1‖ ^ 2 := by
      have hzero_off : ∀ z : Fin N → Bool,
          (¬∀ q, (∀ j s, eChild j s ≠ q) → (∀ r, eOut r ≠ q) → z q = false) →
          ‖extY z * v.ofLp (z ∘ eOut)‖ ^ 2 = 0 := fun z hz => by
        dsimp only [extY]; rw [ite_eq_right hz]; simp
      have hsub : ∑ z ∈ Finset.univ.filter (fun z : Fin N → Bool => z ∘ eOut ∈ E),
            ‖extY z * v.ofLp (z ∘ eOut)‖ ^ 2 =
          ∑ z ∈ Finset.univ.filter (fun z : Fin N → Bool => z ∘ eOut ∈ E ∧
            ∀ q, (∀ j s, eChild j s ≠ q) → (∀ r, eOut r ≠ q) → z q = false),
            ‖extY z * v.ofLp (z ∘ eOut)‖ ^ 2 :=
        (Finset.sum_subset
          (fun z hz => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact hz.1)
          (fun z hz hnot => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz hnot
            exact hzero_off z fun h => hnot ⟨hz, h⟩)).symm
      rw [hsub]
      refine Finset.sum_bij (fun z _ => (z ∘ eOut, fun j s => z (eChild j s.castSucc)))
        (fun z hz => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hz).2.1, Finset.mem_univ _⟩)
        (fun z₁ hz₁ z₂ hz₂ heq => by
          have h1 := congrArg Prod.fst heq
          have h2 := congrArg Prod.snd heq
          funext q
          by_cases hr : ∃ r, eOut r = q
          · obtain ⟨r, rfl⟩ := hr; exact congrFun h1 r
          · by_cases hc : ∃ j : Fin K, ∃ s : Fin (inW j + ancW j), eChild j s.castSucc = q
            · obtain ⟨j, s, rfl⟩ := hc
              have := congrFun (congrFun h2 j) s; exact this
            · have hnotC : ∀ j s, eChild j s ≠ q := fun j s h => by
                revert h
                refine Fin.lastCases ?_ (fun s' => ?_) s
                · intro h; exact hr ⟨⟨j.1, by omega⟩, by rw [← heChild_last]; exact h⟩
                · intro h; exact hc ⟨j, s', h⟩
              rw [(Finset.mem_filter.mp hz₁).2.2 q hnotC (forall_not_of_not_exists hr),
                (Finset.mem_filter.mp hz₂).2.2 q hnotC (forall_not_of_not_exists hr)])
        (fun p hp => ⟨buildZ p.1 p.2,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by
              have : buildZ p.1 p.2 ∘ eOut = p.1 := funext (hbuild_out p.1 p.2)
              rw [this]; exact (Finset.mem_product.mp hp).1,
            hbuild_off p.1 p.2⟩,
          Prod.ext (funext (hbuild_out p.1 p.2))
            (funext fun j => funext fun s => hbuild_child p.1 p.2 j s)⟩)
        (fun z hz => by
          have hbz : buildZ (z ∘ eOut) (fun j s => z (eChild j s.castSucc)) = z := by
            let w0 : Fin (K + aQ + 1) → Bool := z ∘ eOut
            let u0 : NonOut := fun j s => z (eChild j s.castSucc)
            funext q
            change buildZ w0 u0 q = z q
            by_cases hr : ∃ r, eOut r = q
            · obtain ⟨r, rfl⟩ := hr; exact hbuild_out w0 u0 r
            · by_cases hc : ∃ j : Fin K, ∃ s : Fin (inW j + ancW j), eChild j s.castSucc = q
              · obtain ⟨j, s, rfl⟩ := hc; exact hbuild_child w0 u0 j s
              · have hnotC : ∀ j s, eChild j s ≠ q := fun j s h => by
                  revert h
                  refine Fin.lastCases ?_ (fun s' => ?_) s
                  · intro h; exact hr ⟨⟨j.1, by omega⟩, by rw [← heChild_last]; exact h⟩
                  · intro h; exact hc ⟨j, s', h⟩
                rw [hbuild_off w0 u0 q hnotC (forall_not_of_not_exists hr),
                  (Finset.mem_filter.mp hz).2.2 q hnotC (forall_not_of_not_exists hr)]
          rw [hbz])
    rw [hsum_eq, Finset.sum_product]
    have hfactor : ∀ w ∈ E, ∀ u : NonOut,
        ‖extY (buildZ w u) * v.ofLp w‖ ^ 2 =
          (∏ j : Fin K, ‖(ψj j).ofLp (joinBits (u j) (fun _ : Fin 1 => y j))‖ ^ 2) *
            ‖v.ofLp w‖ ^ 2 := fun w _ u => by
      rw [norm_mul, mul_pow]
      congr 1
      dsimp only [extY]
      rw [ite_eq_left (hbuild_off w u), one_mul, norm_prod, Finset.prod_pow]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      refine congrArg (fun a => ‖(ψj j).ofLp a‖) (funext fun s => ?_)
      refine Fin.lastCases ?_ (fun s' => ?_) s
      · rw [Function.update_self, show Fin.last (inW j + ancW j) =
          Fin.natAdd (inW j + ancW j) 0 from rfl, joinBits_natAdd]
      · rw [Function.update_of_ne (Fin.castSucc_ne_last s'), Function.comp_apply,
          hbuild_child w u j s', show s'.castSucc = Fin.castAdd 1 s' from rfl, joinBits_castAdd]
    have hinner : ∀ w ∈ E,
        ∑ u : NonOut, ‖extY (buildZ w u) * v.ofLp w‖ ^ 2 =
          (∑ u : NonOut, ∏ j : Fin K, ‖(ψj j).ofLp (joinBits (u j) (fun _ : Fin 1 => y j))‖ ^ 2) *
            ‖v.ofLp w‖ ^ 2 := fun w hw => by
      rw [Finset.sum_congr rfl fun u _ => hfactor w hw u, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    congr 1
    trans (∏ j : Fin K, ∑ uj : Fin (inW j + ancW j) → Bool,
        ‖(ψj j).ofLp (joinBits uj (fun _ : Fin 1 => y j))‖ ^ 2)
    · exact (Fintype.prod_sum fun j (uj : Fin (inW j + ancW j) → Bool) =>
        ‖(ψj j).ofLp (joinBits uj (fun _ : Fin 1 => y j))‖ ^ 2).symm
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [measureProb]
    refine Finset.sum_bij (fun u _ => joinBits u (fun _ : Fin 1 => y j))
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [show Fin.last (inW j + ancW j) = Fin.natAdd (inW j + ancW j) 0 from rfl,
          joinBits_natAdd]⟩)
      (fun u₁ _ u₂ _ h => funext fun s => by
        have := congrFun h (Fin.castAdd 1 s); simpa using this)
      (fun z hz => ⟨fun s => z (Fin.castAdd 1 s), Finset.mem_univ _, funext fun q => by
        refine Fin.lastCases ?_ (fun s => ?_) q
        · rw [show Fin.last (inW j + ancW j) = Fin.natAdd (inW j + ancW j) 0 from rfl,
            joinBits_natAdd]
          exact (Finset.mem_filter.mp hz).2.symm
        · rw [show s.castSucc = Fin.castAdd 1 s from rfl, joinBits_castAdd]⟩)
      (fun _ _ => rfl)
  refine ⟨Ctop, ?_, ?_, ?_, ?_, ?_⟩
  · exact LayeredCircuit.isOver_comp
      (LayeredCircuit.isOver_parallel _ hCdisj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        exact LayeredCircuit.isOver_mapWires _ (hCB j))
      (LayeredCircuit.isOver_mapWires _ hQB)
  · dsimp only [Ctop]
    rw [LayeredCircuit.depth_comp, LayeredCircuit.depth_mapWires]
    have hPd : Par.depth ≤ Finset.univ.sup fun j : Fin K => (C j).depth :=
      LayeredCircuit.depth_parallel_le _ hCdisj fun D hD => by
        rcases List.mem_map.mp hD with ⟨j, _, rfl⟩
        rw [LayeredCircuit.depth_mapWires]
        exact Finset.le_sup (f := fun j : Fin K => (C j).depth) (Finset.mem_univ j)
    omega
  · dsimp only [Ctop, Par]
    rw [LayeredCircuit.gateCount_comp, LayeredCircuit.gateCount_parallel,
      LayeredCircuit.gateCount_mapWires, List.map_map]
    congr 1
    have hmap : ((List.finRange K).map (LayeredCircuit.gateCount ∘ fun j =>
          (C j).mapWires (eChild j))) = (List.finRange K).map fun j => (C j).gateCount :=
      List.map_congr_left fun j _ => by simp [LayeredCircuit.gateCount_mapWires]
    rw [hmap, Finset.sum_eq_multiset_sum]; rfl
  · -- Part (A): General noisy composition bound `1 - 4 * √(∑ εC + εQ)`.
    intro x y b εC εQ hεC_nn hεQ_nn hCprob hQprob
    let xBlk (j : Fin K) : BitString (inW j) := fun i => x ⟨prefixSum inW j.1 + i.1, by
      have h1 := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
      rw [prefixSum_succ, prefixSum_full] at h1; omega⟩
    let ψj (j : Fin K) : Qubits (inW j + ancW j + 1) := (C j).run (initBasis (xBlk j))
    let S : ℝ := (∑ j : Fin K, εC j) + εQ
    have hS_nn : 0 ≤ S := add_nonneg (Finset.sum_nonneg fun j _ => hεC_nn j) hεQ_nn
    by_cases hS_big : (1 / 4 : ℝ) ≤ S
    · have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt S := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
          rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hS_big
      linarith [measureProb_nonneg (Ctop.run (initBasis x)) (lastQubitEvent inTot aTot b)]
    · push Not at hS_big
      -- Split `Ctop.run (initBasis x) = ψGood + ψBad` where `ψGood` is the `y` summand!
      let term (y' : BitString K) : Qubits N :=
        WithLp.toLp 2 fun z : Fin N → Bool =>
          ((if ∀ q : Fin N, (∀ j : Fin K, ∀ s : Fin (inW j + ancW j + 1), eChild j s ≠ q) →
              (∀ r : Fin (K + aQ + 1), eOut r ≠ q) → z q = false then (1 : ℂ) else 0) *
            ∏ j : Fin K, (ψj j).ofLp
              (Function.update (z ∘ eChild j) (Fin.last (inW j + ancW j)) (y' j))) *
          (Q.run (initBasis y')).ofLp (z ∘ eOut)
      let ψGood : Qubits N := term y
      let ψBad : Qubits N := ∑ y' ∈ Finset.univ.erase y, term y'
      have hsplit : Ctop.run (initBasis x) = ψGood + ψBad := by
        rw [hCtop_decomp x]
        exact (Finset.add_sum_erase Finset.univ term (Finset.mem_univ y)).symm
      -- Norm of `ψGood` and `ψBad`: since `Q.mapWires eOut` is unitary, `‖ψBad‖^2 = 1 - ‖ψGood‖^2`!
      have hE_eq : lastQubitEvent inTot aTot b =
          Finset.univ.filter fun z : Fin N → Bool => z ∘ eOut ∈ lastQubitEvent K aQ b := by
        ext z
        simp only [mem_lastQubitEvent_iff, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.comp_apply, heOut_last]
      have hGood_norm_sq : ‖ψGood‖ ^ 2 =
          ∏ j : Fin K, measureProb (ψj j) (lastQubitEvent (inW j) (ancW j) (y j)) := by
        rw [← measureProb_univ]
        have huniv : (Finset.univ : Finset (Fin N → Bool)) =
            Finset.univ.filter fun z => z ∘ eOut ∈ (Finset.univ : Finset (Fin (K + aQ + 1) →
              Bool)) := by
          ext z; simp
        rw [huniv, hextY_norm_sq x y (Q.run (initBasis y)) Finset.univ, measureProb_univ,
          LayeredCircuit.norm_run, one_pow, mul_one]
      have hGood_meas : measureProb ψGood (lastQubitEvent inTot aTot b) =
          ‖ψGood‖ ^ 2 * measureProb (Q.run (initBasis y)) (lastQubitEvent K aQ b) := by
        rw [hE_eq, hextY_norm_sq x y (Q.run (initBasis y)) (lastQubitEvent K aQ b), hGood_norm_sq]
      -- Compute `‖ψBad‖^2 = 1 - ‖ψGood‖^2` using unitarity of `Q.mapWires eOut`!
      have hBad_norm_sq : ‖ψBad‖ ^ 2 = 1 - ‖ψGood‖ ^ 2 := by
        let preTerm (y' : BitString K) : Qubits N :=
          WithLp.toLp 2 fun z : Fin N → Bool =>
            ((if ∀ q : Fin N, (∀ j : Fin K, ∀ s : Fin (inW j + ancW j + 1), eChild j s ≠ q) →
                (∀ r : Fin (K + aQ + 1), eOut r ≠ q) → z q = false then (1 : ℂ) else 0) *
              ∏ j : Fin K, (ψj j).ofLp
                (Function.update (z ∘ eChild j) (Fin.last (inW j + ancW j)) (y' j))) *
            (ket (initBasis (a := aQ) y')).ofLp (z ∘ eOut)
        have hU_term : ∀ y' : BitString K, (Q.mapWires eOut).eval (preTerm y') = term y' := by
          intro y'
          have hind : ∀ z₁ z₂ : Fin N → Bool, AgreeOff eOut z₁ z₂ →
              ((if ∀ q : Fin N, (∀ j : Fin K, ∀ s, eChild j s ≠ q) →
                  (∀ r, eOut r ≠ q) → z₁ q = false then (1 : ℂ) else 0) *
                ∏ j : Fin K, (ψj j).ofLp
                  (Function.update (z₁ ∘ eChild j) (Fin.last (inW j + ancW j)) (y' j))) =
              ((if ∀ q : Fin N, (∀ j : Fin K, ∀ s, eChild j s ≠ q) →
                  (∀ r, eOut r ≠ q) → z₂ q = false then (1 : ℂ) else 0) *
                ∏ j : Fin K, (ψj j).ofLp
                  (Function.update (z₂ ∘ eChild j) (Fin.last (inW j + ancW j)) (y' j))) := by
            intro z₁ z₂ hag
            congr 1
            · refine if_congr ⟨fun h q h1 h2 => ?_, fun h q h1 h2 => ?_⟩ rfl rfl
              · rw [← hag q h2]; exact h q h1 h2
              · rw [hag q h2]; exact h q h1 h2
            · refine Finset.prod_congr rfl fun j _ => ?_
              refine congrArg (fun u => (ψj j).ofLp u) (funext fun s => ?_)
              by_cases hs : s = Fin.last (inW j + ancW j)
              · subst hs; simp
              · rw [Function.update_of_ne hs, Function.update_of_ne hs, Function.comp_apply,
                  Function.comp_apply]
                exact hag (eChild j s) fun r hr => hs (hdisj_out_nonlast j s r hr.symm).1
          rw [eval_mapWires_factor eOut Q (ket (initBasis y')) _ hind]
          dsimp only [term]
          rw [LayeredCircuit.run_eq_eval_ket]
        let preGood := preTerm y
        let preBad := ∑ y' ∈ Finset.univ.erase y, preTerm y'
        have hUG : (Q.mapWires eOut).eval preGood = ψGood := hU_term y
        have hUB : (Q.mapWires eOut).eval preBad = ψBad := by
          dsimp only [preBad, ψBad]; rw [map_sum]; exact Finset.sum_congr rfl fun y' _ => hU_term y'
        have hnorm_G : ‖ψGood‖ = ‖preGood‖ := by rw [← hUG, LinearIsometryEquiv.norm_map]
        have hnorm_B : ‖ψBad‖ = ‖preBad‖ := by rw [← hUB, LinearIsometryEquiv.norm_map]
        have hnorm_tot : ‖preGood + preBad‖ = 1 := by
          have h1 : (Q.mapWires eOut).eval (preGood + preBad) = Ctop.run (initBasis x) := by
            rw [map_add, hUG, hUB, ← hsplit]
          rw [← LinearIsometryEquiv.norm_map (Q.mapWires eOut).eval, h1, LayeredCircuit.norm_run]
        have horth : ‖preGood + preBad‖ ^ 2 = ‖preGood‖ ^ 2 + ‖preBad‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z _ => ?_
          simp only [WithLp.ofLp_add, Pi.add_apply]
          by_cases hzy : z ∘ eOut = initBasis (a := aQ) y
          · have hB0 : preBad.ofLp z = 0 := by
              dsimp only [preBad]; rw [WithLp.ofLp_sum, Finset.sum_apply]
              refine Finset.sum_eq_zero fun y' hy' => ?_
              have hne : y' ≠ y := Finset.ne_of_mem_erase hy'
              have hne_b : z ∘ eOut ≠ initBasis (a := aQ) y' := fun h => hne (funext fun j => by
                have h1 := congrFun (hzy.symm.trans h) ⟨j.1, by omega⟩
                simp only [initBasis_apply, j.2, ↓reduceDIte] at h1
                exact h1.symm)
              simp [preTerm, ket_apply, hne_b]
            rw [hB0, add_zero, norm_zero, zero_pow two_ne_zero, add_zero]
          · have hG0 : preGood.ofLp z = 0 := by simp [preGood, preTerm, ket_apply, hzy]
            rw [hG0, zero_add, norm_zero, zero_pow two_ne_zero, zero_add]
        rw [hnorm_G, hnorm_B]
        rw [hnorm_tot, one_pow] at horth
        linarith
      have hGood_ge : 1 - ∑ j : Fin K, εC j ≤ ‖ψGood‖ ^ 2 := by
        rw [hGood_norm_sq]
        refine one_sub_sum_le_prod Finset.univ
          (fun j => measureProb (ψj j) (lastQubitEvent (inW j) (ancW j) (y j))) εC
          (fun j _ => measureProb_nonneg _ _)
          (fun j _ => by
            have := measureProb_le_measureProb_univ (ψj j) (lastQubitEvent (inW j) (ancW j) (y j))
            rwa [measureProb_univ, LayeredCircuit.norm_run, one_pow] at this)
          (fun j _ => hεC_nn j)
          (fun j _ => hCprob j)
      have hGood_le1 : ‖ψGood‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖ψBad‖, hBad_norm_sq]
      have hBad_le : ‖ψBad‖ ≤ Real.sqrt S := by
        have h1 : ‖ψBad‖ ^ 2 ≤ S := by dsimp only [S]; linarith
        calc ‖ψBad‖ = Real.sqrt (‖ψBad‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt S := Real.sqrt_le_sqrt h1
      have hGood_meas_ge : 1 - S ≤ measureProb ψGood (lastQubitEvent inTot aTot b) := by
        rw [hGood_meas]
        have h1 : 0 ≤ 1 - ∑ j : Fin K, εC j := by dsimp only [S] at hS_big; linarith
        have h2 : 0 ≤ 1 - εQ := by dsimp only [S] at hS_big; linarith
        have hmul : (1 - ∑ j : Fin K, εC j) * (1 - εQ) ≤
            ‖ψGood‖ ^ 2 * measureProb (Q.run (initBasis y)) (lastQubitEvent K aQ b) :=
          mul_le_mul hGood_ge hQprob h2 (sq_nonneg _)
        have hsum_nn : 0 ≤ ∑ j : Fin K, εC j := Finset.sum_nonneg fun j _ => hεC_nn j
        dsimp only [S]; nlinarith [mul_nonneg hsum_nn hεQ_nn]
      -- Project onto `lastQubitEvent inTot aTot b` and apply triangle inequality!
      let E := lastQubitEvent inTot aTot b
      let proj (v : Qubits N) : Qubits N := WithLp.toLp 2 fun z => if z ∈ E then v.ofLp z else 0
      have hproj_sq : ∀ v : Qubits N, ‖proj v‖ ^ 2 = measureProb v E := fun v => by
        rw [EuclideanSpace.norm_sq_eq, measureProb]
        have hterm : ∀ z : Fin N → Bool, ‖(proj v).ofLp z‖ ^ 2 =
            if z ∈ E then ‖v.ofLp z‖ ^ 2 else 0 := fun z => by dsimp only [proj]; split_ifs <;> simp
        simp_rw [hterm, ← Finset.sum_filter]
        congr 1; ext z; simp
      have hproj_add : proj (ψGood + ψBad) = proj ψGood + proj ψBad := by
        ext z; simp only [proj, WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp
      have hproj_le : ∀ v : Qubits N, ‖proj v‖ ≤ ‖v‖ := fun v => by
        have h1 : ‖proj v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          rw [hproj_sq v, ← measureProb_univ v]; exact measureProb_le_measureProb_univ v E
        nlinarith [norm_nonneg (proj v), norm_nonneg v]
      have htri : ‖proj ψGood‖ - ‖proj ψBad‖ ≤ ‖proj (Ctop.run (initBasis x))‖ := by
        rw [hsplit, hproj_add]
        have := norm_sub_norm_le (proj ψGood + proj ψBad) (proj ψBad)
        have hsub : proj ψGood + proj ψBad - proj ψBad = proj ψGood := add_sub_cancel_right _ _
        rw [hsub] at this
        have hrev := norm_sub_norm_le (proj ψGood) (proj ψBad)
        have h2 := norm_add_le (proj ψGood + proj ψBad) (-proj ψBad)
        rw [norm_neg, add_neg_cancel_right] at h2
        linarith
      have hpg_le1 : ‖proj ψGood‖ ≤ 1 := (hproj_le ψGood).trans (by nlinarith [norm_nonneg ψGood])
      have hpb_le : ‖proj ψBad‖ ≤ Real.sqrt S := (hproj_le ψBad).trans hBad_le
      have hdiff_nn : 0 ≤ ‖proj ψGood‖ - ‖proj ψBad‖ := by
        have h1 : ‖proj ψBad‖ ^ 2 ≤ S := by
          have := hproj_le ψBad
          have h2 : ‖proj ψBad‖ ^ 2 ≤ ‖ψBad‖ ^ 2 := by nlinarith [norm_nonneg (proj ψBad)]
          linarith [hBad_norm_sq, hGood_ge]
        have h2 : 1 - S ≤ ‖proj ψGood‖ ^ 2 := by rw [hproj_sq]; exact hGood_meas_ge
        nlinarith [norm_nonneg (proj ψGood), norm_nonneg (proj ψBad)]
      have hsq_tri : (‖proj ψGood‖ - ‖proj ψBad‖) ^ 2 ≤ measureProb (Ctop.run (initBasis x)) E := by
        rw [← hproj_sq]
        exact pow_le_pow_left₀ hdiff_nn htri 2
      have hS_le_sqrt : S ≤ Real.sqrt S := by
        have hsqrt1 : Real.sqrt S ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hsq : S = Real.sqrt S * Real.sqrt S := (Real.mul_self_sqrt hS_nn).symm
        nlinarith [Real.sqrt_nonneg S]
      have hGood_sq : 1 - S ≤ ‖proj ψGood‖ ^ 2 := by rw [hproj_sq]; exact hGood_meas_ge
      have hmul : ‖proj ψGood‖ * ‖proj ψBad‖ ≤ Real.sqrt S := by
        simpa using mul_le_mul hpg_le1 hpb_le (norm_nonneg _) zero_le_one
      have hfinal : 1 - 4 * Real.sqrt S ≤ measureProb (Ctop.run (initBasis x)) E := by
        nlinarith [sq_nonneg ‖proj ψBad‖, Real.sqrt_nonneg S]
      exact hfinal
  · -- Part (B): Exact classical Boolean combiner formula when `CleanComputes Q g`!
    intro g hQclean x b
    rw [hCtop_decomp x]
    let xBlk (j : Fin K) : BitString (inW j) := fun i => x ⟨prefixSum inW j.1 + i.1, by
      have h1 := prefixSum_mono inW (show j.1 + 1 ≤ K from j.2)
      rw [prefixSum_succ, prefixSum_full] at h1; omega⟩
    let ψj (j : Fin K) : Qubits (inW j + ancW j + 1) := (C j).run (initBasis (xBlk j))
    let extY (y : BitString K) (z : Fin N → Bool) : ℂ :=
      (if ∀ q : Fin N, (∀ j : Fin K, ∀ s : Fin (inW j + ancW j + 1), eChild j s ≠ q) →
          (∀ r : Fin (K + aQ + 1), eOut r ≠ q) → z q = false then (1 : ℂ) else 0) *
        ∏ j : Fin K, (ψj j).ofLp (Function.update (z ∘ eChild j) (Fin.last (inW j + ancW j)) (y j))
    have hQrun : ∀ y : BitString K,
        Q.run (initBasis (a := aQ) y) =
          ket (Function.update (initBasis (a := aQ) y) (Fin.last (K + aQ)) (g y)) := by
      intro y
      have hinit_f : Function.update (initBasis (a := aQ) y) (Fin.last (K + aQ)) false =
          initBasis (a := aQ) y := by
        funext r; by_cases hr : r = Fin.last (K + aQ) <;> simp [hr, initBasis_apply]
      have hc := (cleanComputes_iff Q g).mp hQclean y false
      rw [hinit_f, Bool.false_xor] at hc
      exact hc
    rw [measureProb]
    have hpoint : ∀ z ∈ lastQubitEvent inTot aTot b,
        ‖(∑ y : BitString K, (WithLp.toLp 2 fun z' : Fin N → Bool =>
            extY y z' * (Q.run (initBasis y)).ofLp (z' ∘ eOut) : Qubits N)).ofLp z‖ ^ 2 =
          ∑ y ∈ Finset.univ.filter (fun y : BitString K => g y = b),
            ‖extY y z * (Q.run (initBasis y)).ofLp (z ∘ eOut)‖ ^ 2 := by
      intro z hz
      have hzb : z (Fin.last (inTot + aTot)) = b := (Finset.mem_filter.mp hz).2
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      let yz : BitString K := fun j => z (eOut ⟨j.1, by omega⟩)
      have hzero : ∀ y : BitString K, y ≠ yz →
          extY y z * (Q.run (initBasis y)).ofLp (z ∘ eOut) = 0 := by
        intro y hy
        rw [hQrun y, ket_apply]
        have hne : z ∘ eOut ≠ Function.update (initBasis (a := aQ) y) (Fin.last (K + aQ)) (g y) :=
          fun h => hy (funext fun j => by
            have hj := congrFun h ⟨j.1, by omega⟩
            have hneL : (⟨j.1, by omega⟩ : Fin (K + aQ + 1)) ≠ Fin.last (K + aQ) := fun he => by
              have := congrArg Fin.val he; simp at this; omega
            rw [Function.comp_apply, Function.update_of_ne hneL, initBasis_apply,
              dite_eq_left j.2] at hj
            exact hj.symm)
        simp [hne]
      rw [Finset.sum_eq_single yz (fun y _ hy => hzero y hy)
        (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hgy : g yz = b
      · rw [Finset.sum_eq_single yz
          (fun y _ hy => by rw [hzero y hy, norm_zero, zero_pow two_ne_zero])
          (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ yz, hgy⟩) h)]
      · have hzero_yz : extY yz z * (Q.run (initBasis yz)).ofLp (z ∘ eOut) = 0 := by
          rw [hQrun yz, ket_apply]
          have hne : z ∘ eOut ≠
              Function.update (initBasis (a := aQ) yz) (Fin.last (K + aQ)) (g yz) := fun h => by
            have hL := congrFun h (Fin.last (K + aQ))
            rw [Function.comp_apply, heOut_last, hzb, Function.update_self] at hL
            exact hgy hL.symm
          simp [hne]
        rw [hzero_yz, norm_zero, zero_pow two_ne_zero]
        symm
        refine Finset.sum_eq_zero fun y hy => ?_
        have hne : y ≠ yz := fun h => hgy (h ▸ (Finset.mem_filter.mp hy).2)
        rw [hzero y hne, norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hgy : g y = b := (Finset.mem_filter.mp hy).2
    have hE_eq : lastQubitEvent inTot aTot b =
        Finset.univ.filter fun z : Fin N → Bool => z ∘ eOut ∈ lastQubitEvent K aQ b := by
      ext z; simp only [mem_lastQubitEvent_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.comp_apply, heOut_last]
    have hmeas := hextY_norm_sq x y (Q.run (initBasis y)) (lastQubitEvent K aQ b)
    rw [measureProb] at hmeas
    rw [hE_eq]
    refine hmeas.trans ?_
    rw [hQrun y, measureProb_ket, ite_eq_left (by simp [hgy]), mul_one]

end Papers.arxiv_2601_03243
