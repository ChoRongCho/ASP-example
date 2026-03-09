class ASPProgram:

    def __init__(self):
        self.facts = []
        self.rules = []

    def add_fact(self, fact):
        self.facts.append(fact)

    def add_rule(self, rule):
        self.rules.append(rule)

    def build(self):
        lines = []
        lines += [f"{f}." for f in self.facts]
        lines += [f"{r}." for r in self.rules]
        return "\n".join(lines)