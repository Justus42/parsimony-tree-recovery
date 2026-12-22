module

import Controls.HiddenAxiom

/-! Negative control for the module system: a file that imports this one does not see the private import
above. The import check of the audit must see it. -/

public theorem Controls.byPrivateImport : 1 = 2 := Controls.byHiddenAxiom
