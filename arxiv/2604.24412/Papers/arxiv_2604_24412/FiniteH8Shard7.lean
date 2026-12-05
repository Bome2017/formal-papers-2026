module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.FiniteChecker

/-!
# Finite Witness Shard `7` of `8` for `h = 8` (`n = 23`)

This module verifies top-`3`-bit shard `7` (`highMask 20 S = 7340032`) for `PropertyK1`,
`PropertyK2`, and `(appendixFamily 8 3 470000).card` on `Fin 23`.

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8_shard7`
- `Papers.arxiv_2604_24412.propertyK2_h8_shard7`
- `Papers.arxiv_2604_24412.card_h8_shard7`

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): `h = 8` exhaustive verification, shard `7`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

private theorem propertyK1_h8_shard7_l0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 7340032 = true := by decide

private theorem propertyK1_h8_shard7_l1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 7405568 = true := by decide

private theorem propertyK1_h8_shard7_l2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 7471104 = true := by decide

private theorem propertyK1_h8_shard7_l3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 7536640 = true := by decide

private theorem propertyK1_h8_shard7_l4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 7602176 = true := by decide

private theorem propertyK1_h8_shard7_l5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 7667712 = true := by decide

private theorem propertyK1_h8_shard7_l6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 7733248 = true := by decide

private theorem propertyK1_h8_shard7_l7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 1 7798784 = true := by decide

private theorem propertyK1_h8_shard7_l8 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 7864320 = true := by decide

private theorem propertyK1_h8_shard7_l9 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 7929856 = true := by decide

private theorem propertyK1_h8_shard7_l10 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 7995392 = true := by decide

private theorem propertyK1_h8_shard7_l11 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 1 8060928 = true := by decide

private theorem propertyK1_h8_shard7_l12 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 8126464 = true := by decide

private theorem propertyK1_h8_shard7_l13 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 1 8192000 = true := by decide

private theorem propertyK1_h8_shard7_l14 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 1 8257536 = true := by decide

private theorem propertyK1_h8_shard7_l15 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 0 8323072 = true := by decide

/-- Shard `7` of `PropertyK1` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK1_h8_shard7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 20 4 7340032 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK1_h8_shard7_l0
    propertyK1_h8_shard7_l1) (recAll_step propertyK1_h8_shard7_l2 propertyK1_h8_shard7_l3))
    (recAll_step (recAll_step propertyK1_h8_shard7_l4 propertyK1_h8_shard7_l5) (recAll_step
    propertyK1_h8_shard7_l6 propertyK1_h8_shard7_l7))) (recAll_step (recAll_step (recAll_step
    propertyK1_h8_shard7_l8 propertyK1_h8_shard7_l9) (recAll_step propertyK1_h8_shard7_l10
    propertyK1_h8_shard7_l11)) (recAll_step (recAll_step propertyK1_h8_shard7_l12
    propertyK1_h8_shard7_l13) (recAll_step propertyK1_h8_shard7_l14 propertyK1_h8_shard7_l15))))

private theorem propertyK2_h8_shard7_l0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 13 7340032 = true := by decide

private theorem propertyK2_h8_shard7_l1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 12 7356416 = true := by decide

private theorem propertyK2_h8_shard7_l2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 12 7372800 = true := by decide

private theorem propertyK2_h8_shard7_l3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7389184 = true := by decide

private theorem propertyK2_h8_shard7_l4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 12 7405568 = true := by decide

private theorem propertyK2_h8_shard7_l5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7421952 = true := by decide

private theorem propertyK2_h8_shard7_l6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7438336 = true := by decide

private theorem propertyK2_h8_shard7_l7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7454720 = true := by decide

private theorem propertyK2_h8_shard7_l8 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 12 7471104 = true := by decide

private theorem propertyK2_h8_shard7_l9 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7487488 = true := by decide

private theorem propertyK2_h8_shard7_l10 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7503872 = true := by decide

private theorem propertyK2_h8_shard7_l11 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7520256 = true := by decide

private theorem propertyK2_h8_shard7_l12 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7536640 = true := by decide

private theorem propertyK2_h8_shard7_l13 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7553024 = true := by decide

private theorem propertyK2_h8_shard7_l14 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7569408 = true := by decide

private theorem propertyK2_h8_shard7_l15 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 7585792 = true := by decide

private theorem propertyK2_h8_shard7_l16 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 12 7602176 = true := by decide

private theorem propertyK2_h8_shard7_l17 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7618560 = true := by decide

private theorem propertyK2_h8_shard7_l18 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7634944 = true := by decide

private theorem propertyK2_h8_shard7_l19 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7651328 = true := by decide

private theorem propertyK2_h8_shard7_l20 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7667712 = true := by decide

private theorem propertyK2_h8_shard7_l21 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7684096 = true := by decide

private theorem propertyK2_h8_shard7_l22 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7700480 = true := by decide

private theorem propertyK2_h8_shard7_l23 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 7716864 = true := by decide

private theorem propertyK2_h8_shard7_l24 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7733248 = true := by decide

private theorem propertyK2_h8_shard7_l25 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7749632 = true := by decide

private theorem propertyK2_h8_shard7_l26 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7766016 = true := by decide

private theorem propertyK2_h8_shard7_l27 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 7782400 = true := by decide

private theorem propertyK2_h8_shard7_l28 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7798784 = true := by decide

private theorem propertyK2_h8_shard7_l29 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 7815168 = true := by decide

private theorem propertyK2_h8_shard7_l30 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 7831552 = true := by decide

private theorem propertyK2_h8_shard7_l31 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 8 7847936 = true := by decide

private theorem propertyK2_h8_shard7_l32 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 12 7864320 = true := by decide

private theorem propertyK2_h8_shard7_l33 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7880704 = true := by decide

private theorem propertyK2_h8_shard7_l34 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7897088 = true := by decide

private theorem propertyK2_h8_shard7_l35 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7913472 = true := by decide

private theorem propertyK2_h8_shard7_l36 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7929856 = true := by decide

private theorem propertyK2_h8_shard7_l37 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7946240 = true := by decide

private theorem propertyK2_h8_shard7_l38 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 7962624 = true := by decide

private theorem propertyK2_h8_shard7_l39 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 7979008 = true := by decide

private theorem propertyK2_h8_shard7_l40 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 7995392 = true := by decide

private theorem propertyK2_h8_shard7_l41 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 8011776 = true := by decide

private theorem propertyK2_h8_shard7_l42 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 8028160 = true := by decide

private theorem propertyK2_h8_shard7_l43 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8044544 = true := by decide

private theorem propertyK2_h8_shard7_l44 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 8060928 = true := by decide

private theorem propertyK2_h8_shard7_l45 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8077312 = true := by decide

private theorem propertyK2_h8_shard7_l46 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8093696 = true := by decide

private theorem propertyK2_h8_shard7_l47 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 8 8110080 = true := by decide

private theorem propertyK2_h8_shard7_l48 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 11 8126464 = true := by decide

private theorem propertyK2_h8_shard7_l49 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 8142848 = true := by decide

private theorem propertyK2_h8_shard7_l50 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 8159232 = true := by decide

private theorem propertyK2_h8_shard7_l51 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8175616 = true := by decide

private theorem propertyK2_h8_shard7_l52 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 8192000 = true := by decide

private theorem propertyK2_h8_shard7_l53 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8208384 = true := by decide

private theorem propertyK2_h8_shard7_l54 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8224768 = true := by decide

private theorem propertyK2_h8_shard7_l55 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 8 8241152 = true := by decide

private theorem propertyK2_h8_shard7_l56 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 10 8257536 = true := by decide

private theorem propertyK2_h8_shard7_l57 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8273920 = true := by decide

private theorem propertyK2_h8_shard7_l58 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8290304 = true := by decide

private theorem propertyK2_h8_shard7_l59 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 8 8306688 = true := by decide

private theorem propertyK2_h8_shard7_l60 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 9 8323072 = true := by decide

private theorem propertyK2_h8_shard7_l61 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 8 8339456 = true := by decide

private theorem propertyK2_h8_shard7_l62 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 8 8355840 = true := by decide

private theorem propertyK2_h8_shard7_l63 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 14 7 8372224 = true := by decide

/-- Shard `7` of `PropertyK2` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK2_h8_shard7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 20 13 7340032 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard7_l0 propertyK2_h8_shard7_l1) (recAll_step propertyK2_h8_shard7_l2
    propertyK2_h8_shard7_l3)) (recAll_step (recAll_step propertyK2_h8_shard7_l4
    propertyK2_h8_shard7_l5) (recAll_step propertyK2_h8_shard7_l6 propertyK2_h8_shard7_l7)))
    (recAll_step (recAll_step (recAll_step propertyK2_h8_shard7_l8 propertyK2_h8_shard7_l9)
    (recAll_step propertyK2_h8_shard7_l10 propertyK2_h8_shard7_l11)) (recAll_step (recAll_step
    propertyK2_h8_shard7_l12 propertyK2_h8_shard7_l13) (recAll_step propertyK2_h8_shard7_l14
    propertyK2_h8_shard7_l15)))) (recAll_step (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard7_l16 propertyK2_h8_shard7_l17) (recAll_step propertyK2_h8_shard7_l18
    propertyK2_h8_shard7_l19)) (recAll_step (recAll_step propertyK2_h8_shard7_l20
    propertyK2_h8_shard7_l21) (recAll_step propertyK2_h8_shard7_l22 propertyK2_h8_shard7_l23)))
    (recAll_step (recAll_step (recAll_step propertyK2_h8_shard7_l24 propertyK2_h8_shard7_l25)
    (recAll_step propertyK2_h8_shard7_l26 propertyK2_h8_shard7_l27)) (recAll_step (recAll_step
    propertyK2_h8_shard7_l28 propertyK2_h8_shard7_l29) (recAll_step propertyK2_h8_shard7_l30
    propertyK2_h8_shard7_l31))))) (recAll_step (recAll_step (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard7_l32 propertyK2_h8_shard7_l33) (recAll_step propertyK2_h8_shard7_l34
    propertyK2_h8_shard7_l35)) (recAll_step (recAll_step propertyK2_h8_shard7_l36
    propertyK2_h8_shard7_l37) (recAll_step propertyK2_h8_shard7_l38 propertyK2_h8_shard7_l39)))
    (recAll_step (recAll_step (recAll_step propertyK2_h8_shard7_l40 propertyK2_h8_shard7_l41)
    (recAll_step propertyK2_h8_shard7_l42 propertyK2_h8_shard7_l43)) (recAll_step (recAll_step
    propertyK2_h8_shard7_l44 propertyK2_h8_shard7_l45) (recAll_step propertyK2_h8_shard7_l46
    propertyK2_h8_shard7_l47)))) (recAll_step (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard7_l48 propertyK2_h8_shard7_l49) (recAll_step propertyK2_h8_shard7_l50
    propertyK2_h8_shard7_l51)) (recAll_step (recAll_step propertyK2_h8_shard7_l52
    propertyK2_h8_shard7_l53) (recAll_step propertyK2_h8_shard7_l54 propertyK2_h8_shard7_l55)))
    (recAll_step (recAll_step (recAll_step propertyK2_h8_shard7_l56 propertyK2_h8_shard7_l57)
    (recAll_step propertyK2_h8_shard7_l58 propertyK2_h8_shard7_l59)) (recAll_step (recAll_step
    propertyK2_h8_shard7_l60 propertyK2_h8_shard7_l61) (recAll_step propertyK2_h8_shard7_l62
    propertyK2_h8_shard7_l63))))))

private theorem card_h8_shard7_l0 :
    recCount (appendixMaskMem 3 470000) 16 5 7340032 = 2035 := by decide

private theorem card_h8_shard7_l1 :
    recCount (appendixMaskMem 3 470000) 16 4 7405568 = 847 := by decide

private theorem card_h8_shard7_l2 :
    recCount (appendixMaskMem 3 470000) 16 4 7471104 = 889 := by decide

private theorem card_h8_shard7_l3 :
    recCount (appendixMaskMem 3 470000) 16 3 7536640 = 266 := by decide

private theorem card_h8_shard7_l4 :
    recCount (appendixMaskMem 3 470000) 16 4 7602176 = 859 := by decide

private theorem card_h8_shard7_l5 :
    recCount (appendixMaskMem 3 470000) 16 3 7667712 = 244 := by decide

private theorem card_h8_shard7_l6 :
    recCount (appendixMaskMem 3 470000) 16 3 7733248 = 268 := by decide

private theorem card_h8_shard7_l7 :
    recCount (appendixMaskMem 3 470000) 16 2 7798784 = 56 := by decide

private theorem card_h8_shard7_l8 :
    recCount (appendixMaskMem 3 470000) 16 4 7864320 = 871 := by decide

private theorem card_h8_shard7_l9 :
    recCount (appendixMaskMem 3 470000) 16 3 7929856 = 272 := by decide

private theorem card_h8_shard7_l10 :
    recCount (appendixMaskMem 3 470000) 16 3 7995392 = 268 := by decide

private theorem card_h8_shard7_l11 :
    recCount (appendixMaskMem 3 470000) 16 2 8060928 = 56 := by decide

private theorem card_h8_shard7_l12 :
    recCount (appendixMaskMem 3 470000) 16 3 8126464 = 253 := by decide

private theorem card_h8_shard7_l13 :
    recCount (appendixMaskMem 3 470000) 16 2 8192000 = 57 := by decide

private theorem card_h8_shard7_l14 :
    recCount (appendixMaskMem 3 470000) 16 2 8257536 = 56 := by decide

private theorem card_h8_shard7_l15 :
    recCount (appendixMaskMem 3 470000) 16 1 8323072 = 10 := by decide

/-- Shard `7` subset count (`7307`) for `appendixFamily 8 3 470000`. -/
theorem card_h8_shard7 :
    recCount (appendixMaskMem 3 470000) 20 5 7340032 = 7307 :=
  (recCount_step (recCount_step (recCount_step (recCount_step card_h8_shard7_l0 card_h8_shard7_l1
    rfl) (recCount_step card_h8_shard7_l2 card_h8_shard7_l3 rfl) rfl) (recCount_step
    (recCount_step card_h8_shard7_l4 card_h8_shard7_l5 rfl) (recCount_step card_h8_shard7_l6
    card_h8_shard7_l7 rfl) rfl) rfl) (recCount_step (recCount_step (recCount_step
    card_h8_shard7_l8 card_h8_shard7_l9 rfl) (recCount_step card_h8_shard7_l10 card_h8_shard7_l11
    rfl) rfl) (recCount_step (recCount_step card_h8_shard7_l12 card_h8_shard7_l13 rfl)
    (recCount_step card_h8_shard7_l14 card_h8_shard7_l15 rfl) rfl) rfl) rfl)

end Papers.arxiv_2604_24412

end
