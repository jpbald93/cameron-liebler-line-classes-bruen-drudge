# leancheck — bruen_lean (2026-12-28 19:01 UTC)

- path: ~/bruen_lean
- HEAD: bf56c8ac2af7cd3719df75c95535323c49e001f3
- uncommitted entries: 0

## Layers 1-2 — gate and tamper
```
PASS (150 declarations, standard axioms only)
ok sum_eta_affine_zero rejected
ok card_quadric_value rejected
ok isometry_orbits_sign rejected
ok gcd_odd_value rejected
ok theorem12_half_value rejected
ok bd_isCLClass_compl_sign rejected
ok lemma51_ii_count rejected
ok weil_drops_hyp rejected
ALL 8 TAMPERING TESTS REJECTED
```
## Layers 4,5,8 — mutations, contradiction probe, satisfiability
# Lean statement audit (machine A)

Generated 2026-12-28 20:19 UTC

## TOTAL (per repo, duplicates counted in each repo)
{"thm": 293, "mut": 736, "killed": 729, "surv": 7, "tout": 0, "contra": 0, "sat": 48, "unres": 245, "nohyp": 0, "invalid": 3}

Baseline failures (files skipped): 0

## bruen_lean
- theorems: 293
- step 1 mutants: 736 | killed 729 | killed-timeout 0 | SURVIVED 7 | unattributed 0
- step 2a contradiction probe: CONTRADICTORY 0 | ok 215 | no-hyp 75 | invalid 3 | timeout 0
- step 2b satisfiable: CERTIFIED 48 | unresolved 203 | stmt-invalid 42 | llm-error 0
- step 2b+ satisfiable by linked hand-written witness (separate from CERTIFIED): 0 [0 of them not certified by step 2b] | rejected claims 0
  - SURVIVED detail: 
  - SURVIVOR `O_P0_le_one` [False->True@5]: `False` -> `True`
  - SURVIVED detail: 
  - SURVIVOR `O_P1_le_one` [False->True@5]: `False` -> `True`
  - SURVIVED detail: own proof compiled; downstream errors at lines [366]
  - SURVIVOR `inner_ne_re` [lit2->3@7]: `-(2 * (Fintype.card F : ℝ) + 1) ≤ (∑ z : L, (1 - etaC L z) * (ψ (α ^ 2 + (α ^ Fintype.card F) ^ 2 * z)
      * ψ⁻¹ (β ^ 2 + (β ^ Fintype.card F) ^ 2 * z))).re` -> `-(3 * (Fintype.card F : ℝ) + 1) ≤ (∑ z : L, (1 - etaC L z) * (ψ (α ^ 2 + (α ^ Fintype.card F) ^ 2 * z)
      * ψ⁻¹ (β ^ 2 + (β ^ Fintype.card F) ^ 2 * z))).re`
  - SURVIVED detail: own proof compiled; downstream errors at lines [366]
  - SURVIVOR `inner_ne_re` [lit1->2@34]: `-(2 * (Fintype.card F : ℝ) + 1) ≤ (∑ z : L, (1 - etaC L z) * (ψ (α ^ 2 + (α ^ Fintype.card F) ^ 2 * z)
      * ψ⁻¹ (β ^ 2 + (β ^ Fintype.card F) ^ 2 * z))).re` -> `-(2 * (Fintype.card F : ℝ) + 2) ≤ (∑ z : L, (1 - etaC L z) * (ψ (α ^ 2 + (α ^ Fintype.card F) ^ 2 * z)
      * ψ⁻¹ (β ^ 2 + (β ^ Fintype.card F) ^ 2 * z))).re`
  - SURVIVED detail: own proof compiled; downstream errors at lines [27, 45]
  - SURVIVOR `ringChar_three` [lit3->4@16]: `ringChar (ZMod 3) ≠ 2` -> `ringChar (ZMod 4) ≠ 2`
  - SURVIVED detail: own proof compiled; downstream errors at lines [225, 232, 273]
  - SURVIVOR `neg_one_isSquare` [neg1->1@15]: `IsSquare (-1 : L)` -> `IsSquare (1 : L)`
  - SURVIVED detail: own proof compiled; downstream errors at lines [121, 126]
  - SURVIVOR `many_points` [lit1->2@22]: `Fintype.card F + 1 < Fintype.card (ℙ F (L × L))` -> `Fintype.card F + 2 < Fintype.card (ℙ F (L × L))`
  - needs manual satisfiability check: `bridge_isSqSimilitude_iff` (unresolved)
  - needs manual satisfiability check: `bridge_mem_ptsOn_iff` (unresolved)
  - needs manual satisfiability check: `bridge_mem_singOn_iff` (unresolved)
  - needs manual satisfiability check: `bridge_bdWeight_eq` (unresolved)
  - needs manual satisfiability check: `isCLClass_compl` (unresolved)
  - needs manual satisfiability check: `etaSum_tangent` (stmt-invalid)
  - needs manual satisfiability check: `bdWeight_lineSum` (unresolved)
  - needs manual satisfiability check: `exists_off_point` (stmt-invalid)
  - needs manual satisfiability check: `bd_isCLClass_weights` (unresolved)
  - needs manual satisfiability check: `bd_isCLClass` (unresolved)
  - needs manual satisfiability check: `bd_compl_iff` (unresolved)
  - needs manual satisfiability check: `bd_compl_isCLClass` (unresolved)
  - needs manual satisfiability check: `radon_identity` (unresolved)
  - needs manual satisfiability check: `radon_inversion` (unresolved)
  - needs manual satisfiability check: `mulK_invK` (unresolved)
  - needs manual satisfiability check: `invK_mulK` (unresolved)
  - needs manual satisfiability check: `mulKEquiv_apply` (unresolved)
  - needs manual satisfiability check: `phiA_mulK` (unresolved)
  - needs manual satisfiability check: `isSqSimilitude_mulK` (unresolved)
  - needs manual satisfiability check: `bd_classes_C0` (unresolved)
  - needs manual satisfiability check: `sum_eta_affine` (unresolved)
  - needs manual satisfiability check: `sum_eta_mul_affine` (unresolved)
  - needs manual satisfiability check: `sum_eta_sq_sub` (unresolved)
  - needs manual satisfiability check: `sum_eta_diag` (unresolved)
  - needs manual satisfiability check: `sum_eta_binary` (unresolved)
  - needs manual satisfiability check: `four_ne_zero'` (unresolved)
  - needs manual satisfiability check: `eta_four_mul` (unresolved)
  - needs manual satisfiability check: `card_sqrt` (unresolved)
  - needs manual satisfiability check: `sum_eta_quadratic` (unresolved)
  - needs manual satisfiability check: `card_zeros_diag` (unresolved)
  - needs manual satisfiability check: `card_binary_zeros` (unresolved)
  - needs manual satisfiability check: `eta_binary_tangent` (unresolved)
  - needs manual satisfiability check: `card_nu_fiber` (unresolved)
  - needs manual satisfiability check: `param_L` (unresolved)
  - needs manual satisfiability check: `sum_eta_a` (unresolved)
  - needs manual satisfiability check: `card_ker_nonzero` (unresolved)
  - needs manual satisfiability check: `sum_comp_nu` (unresolved)
  - needs manual satisfiability check: `ptsOn_top` (unresolved)
  - needs manual satisfiability check: `card_quadric` (unresolved)
  - needs manual satisfiability check: `sum_eta_phiA` (unresolved)
  - needs manual satisfiability check: `bdWeight_total` (unresolved)
  - needs manual satisfiability check: `weight_const_on_rays` (unresolved)
  - needs manual satisfiability check: `nu_transversal` (unresolved)
  - needs manual satisfiability check: `ptVal_smul` (unresolved)
  - needs manual satisfiability check: `equation4` (unresolved)
  - needs manual satisfiability check: `equation4_symm` (unresolved)
  - needs manual satisfiability check: `nu_mulK` (unresolved)
  - needs manual satisfiability check: `nu_eq_zero_iff` (unresolved)
  - needs manual satisfiability check: `phiA_apply` (unresolved)
  - needs manual satisfiability check: `card_L_eq` (unresolved)
  - needs manual satisfiability check: `ker_one_dim` (unresolved)
  - needs manual satisfiability check: `ringChar_L_ne_two` (unresolved)
  - needs manual satisfiability check: `algebraMap_isSquare` (unresolved)
  - needs manual satisfiability check: `nu_add_smul` (unresolved)
  - needs manual satisfiability check: `nu_add` (unresolved)
  - needs manual satisfiability check: `phiA_noLine` (unresolved)
  - needs manual satisfiability check: `bd_field_isCLClass` (unresolved)
  - needs manual satisfiability check: `exists_nu_preimage` (unresolved)
  - needs manual satisfiability check: `Cray_zero` (unresolved)
  - needs manual satisfiability check: `c_eq_Cray` (unresolved)
  - needs manual satisfiability check: `Cray_sq_mul` (unresolved)
  - needs manual satisfiability check: `sum_Cray` (unresolved)
  - needs manual satisfiability check: `sum_units_Cray` (unresolved)
  - needs manual satisfiability check: `sum_sq_reindex` (unresolved)
  - needs manual satisfiability check: `sum_L_basis` (unresolved)
  - needs manual satisfiability check: `sum_erase_mul` (unresolved)
  - needs manual satisfiability check: `two_sum_Cray` (unresolved)
  - needs manual satisfiability check: `line_Cray` (unresolved)
  - needs manual satisfiability check: `four_lines` (unresolved)
  - needs manual satisfiability check: `lemma51_ii` (unresolved)
  - needs manual satisfiability check: `lemma51_iii` (unresolved)
  - needs manual satisfiability check: `eta_weight_swap` (unresolved)
  - needs manual satisfiability check: `lemma52` (unresolved)
  - needs manual satisfiability check: `lemma52_second` (unresolved)
  - needs manual satisfiability check: `affine_sum_depends` (stmt-invalid)
  - needs manual satisfiability check: `card_nonsquares_L` (unresolved)
  - needs manual satisfiability check: `affine_line_square_nonsquare` (unresolved)
  - needs manual satisfiability check: `chi_eq_of_parity` (unresolved)
  - needs manual satisfiability check: `lemma53` (unresolved)
  - needs manual satisfiability check: `lemma53_P1` (unresolved)
  - needs manual satisfiability check: `chi_sum_one` (unresolved)
  - needs manual satisfiability check: `zmod2_ne_iff` (unresolved)
  - needs manual satisfiability check: `affine_sum_of_O_empty` (unresolved)
  - needs manual satisfiability check: `O_nonempty` (unresolved)
  - needs manual satisfiability check: `sign_lemma` (unresolved)
  - needs manual satisfiability check: `card_eta_prod` (unresolved)
  - needs manual satisfiability check: `O_P0_le_one` (unresolved)
  - needs manual satisfiability check: `O_P1_le_one` (unresolved)
  - needs manual satisfiability check: `pmap_rep` (unresolved)
  - needs manual satisfiability check: `eta_a_pmap` (unresolved)
  - needs manual satisfiability check: `pmap_ne_self` (unresolved)
  - needs manual satisfiability check: `pmap_pmap` (unresolved)
  - needs manual satisfiability check: `card_singOn_of_tau` (unresolved)
  - needs manual satisfiability check: `c_pmap_tau` (unresolved)
  - needs manual satisfiability check: `c_rep` (unresolved)
  - needs manual satisfiability check: `line_parity` (stmt-invalid)
  - needs manual satisfiability check: `card_odd_cast` (unresolved)
  - needs manual satisfiability check: `sum_wfun_line` (unresolved)
  - needs manual satisfiability check: `lemma61` (stmt-invalid)
  - needs manual satisfiability check: `ortho_alpha` (stmt-invalid)
  - needs manual satisfiability check: `card_line_nonzero` (unresolved)
  - needs manual satisfiability check: `sum_mulChar_ratio` (unresolved)
  - needs manual satisfiability check: `inner_eq` (unresolved)
  - needs manual satisfiability check: `card_eq_pairs` (unresolved)
  - needs manual satisfiability check: `inner_ne_re` (unresolved)
  - needs manual satisfiability check: `lemma62` (unresolved)
  - needs manual satisfiability check: `ghat_mul_sum` (unresolved)
  - needs manual satisfiability check: `lemma63` (unresolved)
  - needs manual satisfiability check: `frobL_apply` (unresolved)
  - needs manual satisfiability check: `pow_q_pow_q` (unresolved)
  - needs manual satisfiability check: `algebraMap_pow_q` (unresolved)
  - needs manual satisfiability check: `a0q_sq` (unresolved)
  - needs manual satisfiability check: `m0_apply` (unresolved)
  - needs manual satisfiability check: `m0_injective` (unresolved)
  - needs manual satisfiability check: `lineVec_injective` (unresolved)
  - needs manual satisfiability check: `lineVec_eq_zero_iff` (unresolved)
  - needs manual satisfiability check: `nu_lineVec` (unresolved)
  - needs manual satisfiability check: `mem_lineW` (unresolved)
  - needs manual satisfiability check: `finrank_lineW` (unresolved)
  - needs manual satisfiability check: `Dlin_apply` (unresolved)
  - needs manual satisfiability check: `tauLin_apply` (unresolved)
  - needs manual satisfiability check: `Dlin_Dlin` (unresolved)
  - needs manual satisfiability check: `mulK_smul` (unresolved)
  - needs manual satisfiability check: `tauLin_tauLin` (unresolved)
  - needs manual satisfiability check: `tauE_apply` (unresolved)
  - needs manual satisfiability check: `tauE_tauE` (unresolved)
  - needs manual satisfiability check: `nu_tauE` (unresolved)
  - needs manual satisfiability check: `tauE_lineVec` (unresolved)
  - needs manual satisfiability check: `tauE_map_lineW` (unresolved)
  - needs manual satisfiability check: `sum_lineW` (unresolved)
  - needs manual satisfiability check: `mulK_assoc` (unresolved)
  - needs manual satisfiability check: `mulK_one` (unresolved)
  - needs manual satisfiability check: `mulK_one_right` (unresolved)
  - needs manual satisfiability check: `mulK_invK_self` (unresolved)
  - needs manual satisfiability check: `nu_invK` (unresolved)
  - needs manual satisfiability check: `nu_smul` (unresolved)
  - needs manual satisfiability check: `sameOrbit_iff` (unresolved)
  - needs manual satisfiability check: `C0_orbit_iff` (unresolved)
  - needs manual satisfiability check: `C_orbit_iff` (unresolved)
  - needs manual satisfiability check: `mem_quadric_iff_direction` (unresolved)
  - needs manual satisfiability check: `IsIsometry.trans` (stmt-invalid)
  - needs manual satisfiability check: `IsIsometry.symm` (stmt-invalid)
  - needs manual satisfiability check: `refl_apply` (stmt-invalid)
  - needs manual satisfiability check: `refl_isometry` (stmt-invalid)
  - needs manual satisfiability check: `refl_self` (stmt-invalid)
  - needs manual satisfiability check: `exists_isometry_singular` (stmt-invalid)
  - needs manual satisfiability check: `exists_isometry_of_eq` (stmt-invalid)
  - needs manual satisfiability check: `polar_ne_zero_of_noLine` (stmt-invalid)
  - needs manual satisfiability check: `pmap_eq_iff` (unresolved)
  - needs manual satisfiability check: `isometry_orbits` (unresolved)
  - needs manual satisfiability check: `mem_map_iff` (unresolved)
  - needs manual satisfiability check: `finrank_map_equiv` (unresolved)
  - needs manual satisfiability check: `map_symm_map` (unresolved)
  - needs manual satisfiability check: `map_map_symm'` (unresolved)
  - needs manual satisfiability check: `isTangentOfSign_map` (stmt-invalid)
  - needs manual satisfiability check: `tangentCount_pmap` (stmt-invalid)
  - needs manual satisfiability check: `tangentCount_const` (stmt-invalid)
  - needs manual satisfiability check: `x_int` (unresolved)
  - needs manual satisfiability check: `kD_spec` (unresolved)
  - needs manual satisfiability check: `kdiff` (unresolved)
  - needs manual satisfiability check: `lemma51_i` (unresolved)
  - needs manual satisfiability check: `mem_ptsOn` (unresolved)
  - needs manual satisfiability check: `sum_line_coords` (unresolved)
  - needs manual satisfiability check: `card_line_vectors` (unresolved)
  - needs manual satisfiability check: `card_ptsOn_line` (unresolved)
  - needs manual satisfiability check: `coords_of_mem` (unresolved)
  - needs manual satisfiability check: `line_types` (stmt-invalid)
## Layers 6,9 — hypothesis ablation and bridge inventory
# gap checks (ablation + bridge inventory)

## hypothesis ablation
jobs 604 | UNUSED 0 | NEEDED 603 | SKIP 1 | timeout 0 | bad-control decls 0


SKIPped (control/replace failed): 1
- `lineSum_of_points` : binder not uniquely located

see inventory.md for the definition table
## Layer 7 — unused-variable linter
linter (library): 0 warnings in 28 files
linter (scratch): 0 warnings in 0 files

## Verdict
| check | result |
|---|---|
| gate (layer 1) | PASS (150 declarations, standard axioms only) |
| tamper (layer 2) | 8/8 planted defects rejected, ALL TAMPERING TESTS REJECTED |
| baseline build | 28 of 28 files ok |
| conclusion mutations (layer 4) | **729/736 rejected** (729 by error, 0 by timeout/heartbeat); 7 SURVIVED, 0 unattributed |
| contradiction probe (layer 5) | 0 contradictory, 215 probed ok — no-hyp 75 probe-invalid 3 |
| satisfiability (layer 8) | 48/293 certified [12 with hypotheses, 32 hypothesis-free binders, 4 closed], 203 unresolved, 42 stmt-invalid |
| satisfiability by linked hand-written witness (layer 8b, separate) | 0 theorems linked (0 not certified by layer 8); 0 rejected claims; layer 8 + 8b: 48/293 credited, 245 unresolved |
| hypothesis ablation (layer 6) | 603 needed, **0 unused**, 1 skipped, 0 timeout; bad controls 0 |
| linter, library (layer 7) | 0 warnings in 28 files |
| linter, scratch (layer 7) | 0 warnings in 0 files |
| bridge inventory (layer 9) | 54 notions, 6 has-bridge, 48 NO-BRIDGE (see inventory.md) |

mutation survivors (classify by hand): `O_P0_le_one` [False->True@5] ; `O_P1_le_one` [False->True@5] ; `inner_ne_re` [lit2->3@7] own proof compiled; downstream errors at lines [366]; `inner_ne_re` [lit1->2@34] own proof compiled; downstream errors at lines [366]; `ringChar_three` [lit3->4@16] own proof compiled; downstream errors at lines [27, 45]; `neg_one_isSquare` [neg1->1@15] own proof compiled; downstream errors at lines [225, 232, 273]; `many_points` [lit1->2@22] own proof compiled; downstream errors at lines [121, 126]

satisfiability not certified (recorded as unresolved, not success): `bridge_isSqSimilitude_iff` (unresolved), `bridge_mem_ptsOn_iff` (unresolved), `bridge_mem_singOn_iff` (unresolved), `bridge_bdWeight_eq` (unresolved), `isCLClass_compl` (unresolved), `etaSum_tangent` (stmt-invalid), `bdWeight_lineSum` (unresolved), `exists_off_point` (stmt-invalid), `bd_isCLClass_weights` (unresolved), `bd_isCLClass` (unresolved), `bd_compl_iff` (unresolved), `bd_compl_isCLClass` (unresolved), `radon_identity` (unresolved), `radon_inversion` (unresolved), `mulK_invK` (unresolved), `invK_mulK` (unresolved), `mulKEquiv_apply` (unresolved), `phiA_mulK` (unresolved), `isSqSimilitude_mulK` (unresolved), `bd_classes_C0` (unresolved), `sum_eta_affine` (unresolved), `sum_eta_mul_affine` (unresolved), `sum_eta_sq_sub` (unresolved), `sum_eta_diag` (unresolved), `sum_eta_binary` (unresolved), `four_ne_zero'` (unresolved), `eta_four_mul` (unresolved), `card_sqrt` (unresolved), `sum_eta_quadratic` (unresolved), `card_zeros_diag` (unresolved)
LEANCHECK DONE Mon Dec 28 09:12:23 PM UTC 2026
