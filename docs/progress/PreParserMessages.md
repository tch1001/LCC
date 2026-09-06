# `LCC/Cparser/PreParserMessages.lean`

Ports all 180 grouped state entries from CompCert's generated
`cparser/pre_parser_messages.ml`. The lookup is total (`Nat → Option String`):
known states return the exact generated diagnostic text, including `$0`, `$1`,
and `$2` stack-fragment placeholders, while unknown states return `none`
instead of raising `Not_found`.

The table is standalone. The future `ErrorReports` port can add the source
fragment substitution and generic fallback without modifying the active
pre-parser or parser files.
