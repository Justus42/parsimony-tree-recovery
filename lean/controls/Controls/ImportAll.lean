module

import all Controls.HiddenAxiom

/-! Negative control for the module system: `import all` gives access to the private axiom of another
module. The import check of the audit must see it. -/

public theorem Controls.byImportAll : 1 = 2 := secret.elim
