#include "snapshot.h"

#include "api/api_context.h"
#include "ast/datatype_decl_plugin.h"

#include <stdexcept>

namespace caffeine {
void snapshot_writer::sort_name(sort* type) {
    if (!type)
        throw std::runtime_error("unresolved datatype field sort");
    if (mk_c(m_context)->dtutil().is_datatype(type)) {
        if (m_seen_datatypes.insert(type).second)
            m_datatypes.push_back(type);
        text("{\"datatype\":");
        name(type->get_name());
        text("}");
        return;
    }
    // A bare name would collapse distinct instances during copy and replay.
    if (type->is_type_var() || type->get_num_parameters() != 0)
        throw unsupported_snapshot_sort{};
    name(type->get_name());
}

void snapshot_writer::datatype_metadata() {
    if (m_datatypes.empty())
        return;
    separator(!m_empty);
    text("{\"datatypes\":[");
    // Datatype fields add dependencies. A type is queued only once, even
    // when recursive or part of a mutually recursive declaration.
    for (std::size_t i = 0; i < m_datatypes.size(); ++i) {
        separator(i != 0);
        datatype(m_datatypes[i]);
    }
    text("]}");
}

void snapshot_writer::datatype(sort* type) {
    // Read the definition descriptors instead of the constructor/accessor
    // caches, which can instantiate new function declarations on demand.
    auto const& plugin = mk_c(m_context)->dtutil().plugin();
    if (!plugin.is_declared(type))
        throw std::runtime_error("observed datatype has no definition");
    auto const& def = plugin.get_def(type);
    if (!def.params().empty())
        throw unsupported_snapshot_sort{};
    text("[");
    name(type->get_name());
    text(",[");
    unsigned ctor_index = 0;
    for (auto const* constructor : def) {
        separator(ctor_index++);
        text("[");
        name(constructor->name());
        text(",[");
        unsigned field_index = 0;
        for (auto const* field : *constructor) {
            separator(field_index++);
            text("[");
            name(field->name());
            text(",");
            sort_name(field->range());
            text("]");
        }
        text("]]");
    }
    text("]]");
}
}
