import Parsimony.Model
import Controls.KernelBypass

/-! Negative control: a false statement "proved" with a false statement from a module that is not
checked. The axiom list is clean and the kernel accepts this file, because the replay trusts
imports. The import check of the audit must reject it. -/

theorem Controls.byOutsideImport : 1 = 2 :=
  Controls.byKernelBypass.elim
