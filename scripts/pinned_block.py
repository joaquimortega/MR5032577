#!/usr/bin/env python3
"""Regenerate the Lean block of blueprint/README.md §4 from the project files (pinned names)."""
import pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
R = root / "CountingStatistics"
order = [('M01','Kernel'),('M01b','Determinantal'),('M02','BV'),('M02b','Perimeter'),('M03','Gaussian'),
         ('M05','Smooth'),('M04a','Polarization'),('M04','Reduction'),('M06','Bulk'),('M07','Ginibre'),
         ('M07b','GinibreBulk'),('M08','Erfc'),('M09','EdgeIntegrals'),('M10','RiemannSum'),('M11','Printed'),('M12e','EdgeTheorem'),('M13','GinibreEdge'),('M14','OrthoPolys'),('M15','Obstacle'),('M16','Equilibrium'),('M17','MatrixModel'),('M18','BulkKernel/Main'),('Final','Final')]
PINNED = {
 'M01': ['isReproducingFamily_corrKernel','pairEnergy_indicator_eq','kernelVariance_le_lintegral_diag'],
 'M01b': ['variance_linearStatistic','numberVariance_eq_kernelVariance'],
 'M02': ['weightedVariation_le_lintegral','lintegral_le_weightedVariation'],
 'M02b': ['weightedVariation_indicator_eq_lintegral'],
 'M03': ['gaussEnergy3_le','lintegral_norm_rpow_mul_exp_dA','lintegral_abs_clm_mul_exp_dA'],
 'M05': ['tendsto_gaussEnergy_smooth','gaussEnergy_smooth_le'],
 'M04a': ['norm_diag_sub_le','norm_sq_sub_modelKernel_le'],
 'M04': ['exists_pairEnergy_gaussEnergy'],
 'M06': ['prop51','prop51_printed_false','theorem11','theorem11_hausdorff','cor58'],
 'M07': ['ginibre_isOrthonormalPolys','corrKernel_ginibre','norm_corrKernel_ginibre_le','qLap_ginibreQ',
         'ginibre_bulkPotential','ginibre_kernelEstimates'],
 'M07b': ['theorem11_ginibre','prop51_printed_false_ginibre'],
 'M08': ['erfc_ofReal','re_erfc_mul_I','integral_exp_quadratic_eq_erfc','integral_exp_quadratic_eq_erfc_printed_false','lemma14_integral',
         'lemma14_integral_not_isBigO'],
 'M09': ['integral_exp_mul_norm_erfc_sq','lemma62','edgeProfile_zero','tendsto_edgeProfile_atBot',
         'tendsto_edgeProfile_atTop','edge_constant'],
 'M10': ['lemma42','lemma42_printed_false','lemma42_printed_endpoint_false'],
 'M11': ['lemma13_printed_false','lemma14_printed_false','lemma63_integral','theorem12_printed_false'],
 'M12e': ['theorem12_corrected','theorem12_corrected_uniform','theorem12_corrected_tendstoUniformlyOn',
          'theorem12_corrected_szego'],
 'M13': ['theorem12_ginibre','theorem12_ginibre_uniform','theorem12_ginibre_uniform_arcLength',
         'lintegral_sphere_sqrt_qLap_dilatedGinibre'],
 'M14': ['isOrthonormalPolys_orthoPolys','eq_of_isOrthonormalPolys','corrKernel_eq_of_isOrthonormalPolys',
         'lintegral_jointDensity_pos_lt_top','isProbabilityMeasure_eigenvalueLaw_of_growth','prop51_canonical',
         'theorem11_canonical','theorem11_hausdorff_canonical','cor58_canonical'],
 'M15': ['obstacle_le','obstacle_growth','isGreatest_obstacle','isGreatest_obstacle_twoSided',
         'bulkPotential_obstacle','obstacle_ginibreQ','predroplet_ginibreQ'],
 'M16': ['isMinOn_equilibriumMeasure','eq_equilibriumMeasure_of_isMinOn',
         'eq_equilibriumMeasure_of_isMinOn_compactSupport','eq_equilibriumMeasure_of_isMinOn_logarithmicEnergy_add',
         'isCompact_droplet','droplet_nonempty','equilibriumMeasure_ginibreQ','droplet_ginibreQ'],
 'M17': ['normalMatrixVolume_eq_restrict_separable','exists_lintegral_normalMatrixVolume_eq',
         'lintegral_charpoly_roots_matrixModel','matrixModelZ_pos','matrixModelZ_lt_top',
         'isProbabilityMeasure_matrixModel','numberVariance_eq_evariance_eigenvalueCount'],
 'M18': ['kernelEstimates_droplet','kernelEstimates_of_subset_predroplet','droplet_subset_predroplet'],
 'Final': ['prop51_droplet','prop51_printed_false_droplet','theorem11_droplet','theorem11_hausdorff_droplet','cor58_droplet',
           'ginibre_kernelEstimates_droplet','theorem11_droplet_ginibre'],
}
MAIN = {'isReproducingFamily_corrKernel','variance_linearStatistic','numberVariance_eq_kernelVariance',
 'weightedVariation_indicator_eq_lintegral','prop51','prop51_printed_false','theorem11',
 'theorem11_hausdorff','cor58','ginibre_isOrthonormalPolys','ginibre_bulkPotential',
 'ginibre_kernelEstimates','theorem11_ginibre','prop51_printed_false_ginibre','integral_exp_quadratic_eq_erfc',
 'integral_exp_quadratic_eq_erfc_printed_false','lemma14_integral','lemma14_integral_not_isBigO',
 'integral_exp_mul_norm_erfc_sq','lemma62','edgeProfile_zero','tendsto_edgeProfile_atBot',
 'tendsto_edgeProfile_atTop','edge_constant','lemma42','lemma42_printed_false','lemma42_printed_endpoint_false','lemma13_printed_false',
 'lemma14_printed_false','lemma63_integral','theorem12_printed_false','theorem12_ginibre',
 'theorem12_ginibre_uniform','isOrthonormalPolys_orthoPolys','eq_of_isOrthonormalPolys',
 'isProbabilityMeasure_eigenvalueLaw_of_growth','prop51_canonical','theorem11_canonical',
 'theorem11_hausdorff_canonical','cor58_canonical','theorem12_corrected','theorem12_corrected_uniform',
 'theorem12_corrected_tendstoUniformlyOn','theorem12_corrected_szego','isGreatest_obstacle',
 'isGreatest_obstacle_twoSided','bulkPotential_obstacle','obstacle_ginibreQ',
 'theorem12_ginibre_uniform_arcLength','eq_equilibriumMeasure_of_isMinOn',
 'eq_equilibriumMeasure_of_isMinOn_compactSupport','isCompact_droplet','droplet_ginibreQ',
 'kernelEstimates_droplet','droplet_subset_predroplet','prop51_printed_false_droplet',
 'prop51_droplet','theorem11_droplet','theorem11_hausdorff_droplet','cor58_droplet',
 'ginibre_kernelEstimates_droplet','theorem11_droplet_ginibre','normalMatrixVolume_eq_restrict_separable',
 'lintegral_charpoly_roots_matrixModel','isProbabilityMeasure_matrixModel',
 'numberVariance_eq_evariance_eigenvalueCount'}
files = {p: p.read_text() for p in sorted(R.rglob("*.lean"))}
out = ["```lean"]
missing = []
for tag, name in order:
    out.append(f"/-! {tag} `{name}.lean` (and `{name}/*.lean`) -/")
    for nm in PINNED[tag]:
        hits = [m.group(0) for t in files.values()
                for m in re.finditer(r"^theorem " + re.escape(nm) + r"\b.*?(?= :=)", t, re.M | re.S)]
        if len(hits) != 1:
            missing.append(f"{nm}: {len(hits)}"); continue
        if nm in MAIN: out.append("-- ★")
        out.append(hits[0] + "\n")
out.append("```")
if missing: print("WARNING, not found exactly once (kept out of the block):", ", ".join(missing))
r = root / "blueprint" / "README.md"; t = r.read_text()
i = t.index("```lean", t.index("## 4. Pinned statements")); j = t.index("\n```\n", i + 7) + 5
r.write_text(t[:i] + "\n".join(out) + "\n" + t[j:])
print("README §4 regenerated:", sum(len(v) for v in PINNED.values()), "statements")
